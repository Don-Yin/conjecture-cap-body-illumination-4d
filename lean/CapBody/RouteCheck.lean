import Lean

/-! Audit command for the new proof route. It follows actual constants in types and proof
terms, not the import list. Core/Mathlib cannot depend on later project modules. -/
open Lean Elab Command
namespace TwoFrameRouteCheck

/-- These come from the pinned toolchain or Mathlib's pinned dependencies. All other
modules, including new ones with a different namespace, are inspected. -/
private def foundation (m : Name) : Bool :=
  #[`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
    `ImportGraph, `LeanSearchClient, `Cli, `Lake].any fun n => n.isPrefixOf m

private def tableModule (m : Name) : Bool :=
  #[`CapBody.Numbers, `CapBody.Dual, `CapBody.WeightCertificate, `CapBody.MissCertificate,
    `CapBody.AreaCertificate, `CapBody.Audit].contains m

private def tableName (c : Name) : Bool :=
  #[`CapBody.gaugeRows, `CapBody.ten_directions, `CapBody.ten_of_uniform_rows,
    `CapBody.ten_of_rows, `CapBody.region_budget, `CapBody.all_coefficients].contains c

private def scan (root : Name) : CommandElabM (Array Name × Array Name) := do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut mods : NameSet := {}
  let mut bad : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if visited.contains c then continue
    visited := visited.insert c
    if let some i := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[i.toNat]!
      if foundation m then continue
      mods := mods.insert m
      if tableModule m || tableName c then bad := bad.insert c
    let some ci := env.find? c | throwError "unresolved declaration {c}"
    let mut deps := ci.type.getUsedConstants
    match ci with
    | .defnInfo v => deps := deps ++ v.value.getUsedConstants
    | .thmInfo v => deps := deps ++ v.value.getUsedConstants
    | .opaqueInfo v => deps := deps ++ v.value.getUsedConstants
    | .inductInfo v => deps := deps ++ v.ctors.toArray
    | .ctorInfo v => deps := deps.push v.induct
    | .recInfo v => deps := deps ++ v.all.toArray
    | .axiomInfo _ => throwError "project axiom: {c}"
    | .quotInfo _ => pure ()
    todo := todo ++ deps
  return (mods.toList.toArray.qsort Name.lt, bad.toList.toArray.qsort Name.lt)

elab "#check_no_table " id:ident : command => do
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (mods, bad) ← scan root
  unless bad.isEmpty do throwError "{root} reaches the table route: {bad}"
  let axioms ← liftCoreM <| collectAxioms root
  unless axioms.all (fun a => #[``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "{root} reaches extra axioms: {axioms}"
  logInfo m!"{root}: no old numerical table or conclusion in the proof closure; project modules {mods}"

elab "#check_table_control " id:ident : command => do
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (_, bad) ← scan root
  if bad.isEmpty then throwError "negative control did not detect the old table route"
  logInfo m!"{root}: detected old numerical route ({bad.size} forbidden dependencies)"

end TwoFrameRouteCheck
