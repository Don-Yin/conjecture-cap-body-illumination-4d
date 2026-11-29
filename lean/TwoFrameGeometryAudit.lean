import CapBody.TwoFrameGeometry
import CapBody.TwoFrameGeometry.Checks
import CapBody.TwoFrameAssembly

/-! Dependency audit of the two endpoints of `CapBody/TwoFrameGeometry.lean` and of the
assembled theorem of `CapBody/TwoFrameAssembly.lean`; run with
`lake env lean TwoFrameGeometryAudit.lean`. Elaboration fails (non-zero exit) if a statement
is not the one built from `CapBody/TwoFrameSpec.lean`, if an axiom other than the three
standard ones is used, if any constant reachable from a proof belongs to the old table route,
if a module of that route is imported at all, or if the same detector does not reject the
old conclusion `CapBody.ten_of_uniform_rows` (negative control). -/
open Lean Elab Command

/-- The assembled theorem against the target written out with Mathlib notions only: a convex
union of the closed unit ball of `ℝ⁴` and finitely many spikes has ten unit directions such
that from every boundary point some ray enters the interior. -/
example : ∀ K : Set (EuclideanSpace ℝ (Fin 4)),
    (Convex ℝ K ∧ ∃ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 4)), (∀ i, 1 < ‖p i‖) ∧
      K = Metric.closedBall 0 1 ∪ ⋃ i, convexHull ℝ (insert (p i) (Metric.closedBall 0 1))) →
    ∃ v : Fin 10 → EuclideanSpace ℝ (Fin 4), (∀ i, ‖v i‖ = 1) ∧
      ∀ x ∈ frontier K, ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • v i ∈ interior K :=
  CapBody.TwoFrames.ten_directions_frame_mixture

namespace TwoFrameAudit

/-- Every constant reachable from `root` through types, values, constructors and recursors. -/
def reachable (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet do
        if !seen.contains m then todo := todo.push m
  return seen

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `«this file»

/-- Old-route constants that are in the import closure (the specification itself imports
`CapBody.SphereAnalysis`). The double backquotes make Lean check that each name exists. -/
def forbiddenConstants : List Name := [
  -- the 73-row table, its rows and its tiling
  ``CapBody.gaugeRows, ``CapBody.paperRows, ``CapBody.Row, ``CapBody.scale, ``CapBody.columnOK,
  ``CapBody.tiles, ``CapBody.tick, ``CapBody.scaled, ``CapBody.SphericalRows, ``CapBody.locate,
  ``CapBody.meshCoverage, ``CapBody.dualTotal, ``CapBody.packingDual, ``CapBody.paperDual,
  ``CapBody.fiveMore, ``CapBody.row_range, ``CapBody.tick_last, ``CapBody.tick_mono,
  -- the old budget, averaging, patching and conclusions
  ``CapBody.region_budget, ``CapBody.ten_of_spherical_rows, ``CapBody.ten_of_regions,
  ``CapBody.ten_of_uniform_regions, ``CapBody.ten_of_uniform_rows, ``CapBody.patch_rotation,
  ``CapBody.existsAtMostFive, ``CapBody.small_no_miss, ``CapBody.threshold_miss,
  -- the old simplex-only miss bound and its clipping constant
  ``CapBody.miss_upper, ``CapBody.upper4, ``CapBody.psi, ``CapBody.lens4, ``CapBody.LensLaw,
  ``CapBody.LensIntegralLaw, ``CapBody.lens_of_integral, ``CapBody.lensIntegralLaw_of_diskProjectionLaw,
  ``CapBody.five_bonferroni, ``CapBody.pairs, ``CapBody.missedRegion, ``CapBody.Miss,
  ``CapBody.miss_iff, ``CapBody.miss_mono, ``CapBody.cutoff_null, ``CapBody.cap_boundary_null,
  -- the packing-weight (gauge) column
  ``CapBody.weight, ``CapBody.weight4, ``CapBody.mean_weight, ``CapBody.height, ``CapBody.score,
  ``CapBody.sumScores, ``CapBody.pointwiseGauge, ``CapBody.meanPacking, ``CapBody.separatedMean,
  ``CapBody.separationFactor, ``CapBody.angularMean]

/-- No constant of these imported modules may be reachable. -/
def forbiddenModules : List Name := [`CapBody.Numbers, `CapBody.Row, `CapBody.Dual,
  `CapBody.Bridge, `CapBody.Bonferroni, `CapBody.Angular, `CapBody.Mean, `CapBody.Packing]

/-- These modules of the published package may not be imported at all. -/
def unimportedModules : List Name := [`CapBody, `CapBody.Audit, `CapBody.TenDirections,
  `CapBody.MissCertificate, `CapBody.WeightCertificate, `CapBody.AreaCertificate,
  `CapBody.AngleBounds, `CapBody.NineObstruction, `CapBody.Obstruction, `CapBody.Tangent]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The old-route constants and old-route-module constants reachable from `root`. -/
def oldRouteHits (env : Environment) (root : Name) : List Name × List Name :=
  let cl := reachable env root
  (forbiddenConstants.filter cl.contains,
    cl.toList.filter (fun n => forbiddenModules.contains (moduleOf env n)))

def auditRoot (root : Name) (expected : Expr) (listing : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? root | throwError "missing {root}"
  unless ci.type == expected do throwError "statement differs from the interface: {ci.type}"
  unless ci matches .thmInfo _ do throwError "{root} is not a theorem"
  logInfo m!"statement: {root} : {ci.type}"
  let axioms ← liftCoreM (collectAxioms root)
  let extra := axioms.toList.filter (!standardAxioms.contains ·)
  unless extra.isEmpty do throwError "non-standard axioms: {extra}"
  logInfo m!"axioms of {root}: {axioms.toList}"
  let cl := reachable env root
  let capbody := cl.toList.filter (fun n => (moduleOf env n).getRoot == `CapBody)
  let (hits,modHits) := oldRouteHits env root
  unless hits.isEmpty do throwError "old-route constants are used: {hits}"
  unless modHits.isEmpty do throwError "constants of old-route modules are used: {modHits}"
  logInfo m!"{root}: {cl.size} reachable constants, {capbody.length} from CapBody modules; none of the {forbiddenConstants.length} listed old-route constants, none declared in {forbiddenModules}"
  let mods := (capbody.map (moduleOf env)).eraseDups.toArray.qsort (fun a b => a.toString < b.toString)
  logInfo m!"{root}: CapBody modules with a reachable constant: {mods.toList}"
  if listing then
    for m in mods do
      let names := (capbody.filter (fun n => moduleOf env n == m)).toArray.qsort
        (fun a b => a.toString < b.toString)
      let shown := names.toList.filter (fun n => !n.isInternalDetail)
      logInfo m!"{m} ({names.size} reachable, {shown.length} shown): {shown}"

elab "#two_frame_audit" : command => do
  let env ← getEnv
  -- the interface is the one of the two specification modules
  for n in [``CapBody.TwoFrames.ScalarBudget, ``CapBody.TwoFrames.LargeCapLaw, ``CapBody.TwoFrames.m5,
      ``CapBody.TwoFrames.m8, ``CapBody.TwoFrames.missBound, ``CapBody.TwoFrames.pairLens,
      ``CapBody.TwoFrames.cutoff] do
    unless moduleOf env n == `CapBody.TwoFrameSpec do
      throwError "{n} is not defined in CapBody.TwoFrameSpec"
  unless moduleOf env ``CapBody.TenDirectionTarget == `CapBody.Targets do
    throwError "TenDirectionTarget is not the one of CapBody.Targets"
  unless moduleOf env ``CapBody.TwoFrames.large_cap_law == `CapBody.LargeCap do
    throwError "large_cap_law is not the one of CapBody.LargeCap"
  unless moduleOf env ``CapBody.TwoFrames.scalar_budget == `CapBody.TwoFrameScalar do
    throwError "scalar_budget is not the one of CapBody.TwoFrameScalar"
  logInfo "interface: ScalarBudget, LargeCapLaw, m5, m8, missBound, pairLens, cutoff come from CapBody.TwoFrameSpec; TenDirectionTarget from CapBody.Targets; large_cap_law from CapBody.LargeCap; scalar_budget from CapBody.TwoFrameScalar"
  -- no module of the old conclusion is imported
  let imported := env.header.moduleNames.toList
  let impHits := unimportedModules.filter imported.contains
  unless impHits.isEmpty do throwError "old-route modules are imported: {impHits}"
  logInfo m!"not imported at all: {unimportedModules}"
  -- negative control: the detector must reject the old conclusion
  let (hits,modHits) := oldRouteHits env ``CapBody.ten_of_uniform_rows
  if hits.isEmpty || modHits.isEmpty then
    throwError "negative control failed: the detector accepts CapBody.ten_of_uniform_rows"
  logInfo m!"negative control: CapBody.ten_of_uniform_rows is rejected ({hits.length} listed old-route constants, {modHits.length} constants of old-route modules, e.g. {hits.take 6})"
  -- the two endpoints
  let t₁ ← liftTermElabM do
    let stx ← `(CapBody.TwoFrames.ScalarBudget → CapBody.TwoFrames.LargeCapLaw → CapBody.TenDirectionTarget)
    instantiateMVars (← Term.elabType stx)
  auditRoot ``CapBody.TwoFrames.ten_of_two_frame_bounds t₁ true
  let t₂ ← liftTermElabM do
    let stx ← `(CapBody.TwoFrames.ScalarBudget → CapBody.TenDirectionTarget)
    instantiateMVars (← Term.elabType stx)
  auditRoot ``CapBody.TwoFrames.ten_of_scalar_budget t₂ false
  let t₃ ← liftTermElabM do
    let stx ← `(CapBody.TenDirectionTarget)
    instantiateMVars (← Term.elabType stx)
  auditRoot ``CapBody.TwoFrames.ten_directions_frame_mixture t₃ false

#two_frame_audit

end TwoFrameAudit
