import CapBody.TwoFrameGeometry

/-! Consistency and sharpness checks for the geometric half. None is used by
`ten_of_two_frame_bounds`.

* For the simplex the miss region and the miss event are, by definition, those of the
  published package, so the general frame notions do not weaken what a miss means.
* The strict thresholds cannot be relaxed to equality: at `sin r = 1/4` (simplex) and at
  `sin r = 1/2` (signed axes) some unit target lies in no open hit cap.
* The eight signed axes have four antipodal and twenty-four orthogonal unordered pairs.
* The expected total `1099/100` leaves a margin of exactly `1/100`: ten large caps
  instead of nine would give eleven, not less than eleven. -/
namespace CapBody.TwoFrames
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

theorem frameMissed_simplex (r : ℝ) : frameMissed simplex r = missedRegion r := rfl

theorem frameMiss_simplex (R : Rotation) (p : E) : FrameMiss simplex R p ↔ Miss R p := Iff.rfl

/-- The antipode of a vertex is in no open hit cap when `sin r = 1/4`. -/
theorem simplex_threshold_sharp : (frameMissed simplex (arcsin (1/4))).Nonempty := by
  refine ⟨⟨-simplex 0,by simp [simplex_unit]⟩,fun hc => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  have h : cos (π/2 - arcsin (1/4)) < ⟪simplex i,-simplex 0⟫_ℝ := hi
  rw [cos_pi_div_two_sub,sin_arcsin (by norm_num) (by norm_num),inner_neg_right,simplex_gram] at h
  split_ifs at h <;> linarith

/-- The diagonal `(1/2,1/2,1/2,1/2)` is in no open hit cap when `sin r = 1/2`. -/
theorem axes_threshold_sharp : (frameMissed axes (π/6)).Nonempty := by
  let z : E := !₂[1/2,1/2,1/2,1/2]
  have hz : ‖z‖ = 1 := by
    have h : ‖z‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [z,Fin.sum_univ_four]; norm_num
    nlinarith [norm_nonneg z]
  refine ⟨⟨z,by simp [hz]⟩,fun hc => ?_⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hc
  have h : cos (π/2 - π/6) < ⟪axes k,z⟫_ℝ := hk
  rw [cos_pi_div_two_sub,sin_pi_div_six,axes_inner] at h
  obtain ⟨i,a⟩ := k
  fin_cases i <;> cases a <;> simp [z] at h <;> linarith

theorem axes_card : Fintype.card (Fin 4 × Bool) = 8 := by simp

/-- Twenty-eight unordered pairs of signed axes: four antipodal, twenty-four orthogonal. -/
theorem axes_pair_counts :
    ((Finset.univ : Finset (Fin 4 × Bool)).offDiag \ axesPairs).card = 2*4 ∧
      axesPairs.card = 2*24 ∧ (Finset.univ : Finset (Fin 4 × Bool)).offDiag.card = 2*28 := by
  decide

/-- With nine large caps the expected total is `1099/100`; with ten it would be eleven. -/
theorem mixture_margin : (5/6 : ℝ)*5 + (1/6)*8 + 27/5 + 9/100 = 1099/100 ∧
    (5/6 : ℝ)*5 + (1/6)*8 + 27/5 + 10/100 = 11 := by constructor <;> norm_num

/-- The statement proved is exactly the interface of `CapBody/TwoFrameSpec.lean`. -/
example : ScalarBudget → LargeCapLaw → TenDirectionTarget := ten_of_two_frame_bounds

/-- After composing with the packing worker's `large_cap_law : LargeCapLaw`. -/
example : ScalarBudget → TenDirectionTarget := ten_of_scalar_budget

example : ten_of_scalar_budget = fun scalar => ten_of_two_frame_bounds scalar large_cap_law := rfl

#print axioms simplex_threshold_sharp
#print axioms axes_threshold_sharp
#print axioms axes_pair_counts
end
end CapBody.TwoFrames
