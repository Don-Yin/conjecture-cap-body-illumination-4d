import CapBody.LargeCap

/-! Optional consumer of the two interface propositions for one normalized tip list.

Not needed for `large_cap_law`. It records where `LargeCapLaw` and `ScalarBudget` meet: summed
over tips with disjoint open base caps, the right-hand side of `ScalarBudget` is at most
`27/5 + 9/100`. `PolarLaw` stays a hypothesis here (the cap-area formula on `S³`). -/
namespace CapBody.TwoFrames
open Real Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- The open base cap of a tip lies in its visible cone; the cap radius is exactly `radius p`. -/
theorem visible_of_open {p : E} (hp : 1 < ‖p‖) {z : S3}
    (hz : z ∈ openCap (center p) (radius p)) : (z : E) ∈ visible p := by
  have hn : 0 < ‖p‖ := by linarith
  have h : cos (radius p) < ⟪center p, (z : E)⟫_ℝ := hz
  rw [cos_radius hp, center, real_inner_smul_left, ← real_inner_comm p (z : E)] at h
  change ‖(z : E)‖ < ⟪(z : E), p⟫_ℝ
  rw [sphere_unit]
  apply (mul_lt_mul_iff_right₀ (inv_pos.mpr hn)).mp
  simpa using h

/-- Disjoint open base caps have total normalized area at most one. -/
theorem open_area_budget (σ : Measure S3) [IsProbabilityMeasure σ] (polar : PolarLaw σ)
    {t : Finset E} (ht : ∀ p ∈ t, 1 < ‖p‖)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    ∑ p ∈ t, area4 (radius p) ≤ 1 := by
  let C (p : E) := openCap (center p) (radius p)
  have hdis : (t : Set E).PairwiseDisjoint C := by
    intro p h q h' hn; apply Set.disjoint_left.mpr; intro z hz hz'
    exact Set.disjoint_left.mp (hd _ h _ h' hn) (visible_of_open (ht _ h) hz)
      (visible_of_open (ht _ h') hz')
  have he : ∑ p ∈ t, area4 (radius p) = ∑ p ∈ t, σ.real (C p) :=
    Finset.sum_congr rfl fun p h => (open_area σ polar (center_unit (ht p h))
      ⟨(radius_range (ht p h)).1.le, by linarith [(radius_range (ht p h)).2, pi_pos]⟩).symm
  rw [he, ← measureReal_biUnion_finset hdis (fun _ _ => meas_openCap ..)]
  exact measureReal_le_one

/-- The right-hand side of `ScalarBudget`, summed over the tips. -/
theorem rhs_budget (σ : Measure S3) [IsProbabilityMeasure σ] (polar : PolarLaw σ)
    (law : LargeCapLaw) {t : Finset E} (ht : ∀ p ∈ t, 1 < ‖p‖)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    ∑ p ∈ t, ((27/5) * area4 (radius p) + (if cutoff ≤ radius p then 1/100 else 0)) ≤
      549/100 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [open_area_budget σ polar ht hd, large_tips_penalty_of_law law ht hd]

/-- Both interface propositions used together: the summed frame-mixture miss bounds.
With `5·(5/6) + 8·(1/6) = 11/2` initial directions this is the total `1099/100 < 11`. -/
theorem mixture_budget (σ : Measure S3) [IsProbabilityMeasure σ] (polar : PolarLaw σ)
    (scalar : ScalarBudget) (law : LargeCapLaw) {t : Finset E} (ht : ∀ p ∈ t, 1 < ‖p‖)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    ∑ p ∈ t, (5 * m5 (radius p) + m8 (radius p)) / 6 ≤ 549/100 :=
  (Finset.sum_le_sum fun p h => scalar _ (radius_range (ht p h))).trans
    (rhs_budget σ polar law ht hd)

#print axioms open_area_budget
#print axioms rhs_budget
#print axioms mixture_budget
end
end CapBody.TwoFrames
