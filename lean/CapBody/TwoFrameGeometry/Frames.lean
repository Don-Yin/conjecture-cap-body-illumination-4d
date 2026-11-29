import CapBody.TwoFrameGeometry.MissBound

/-! The two frames of the hand proof. The regular simplex has five members and ten pairs at
angle `2 beta`, covering every unit target at height `1/4`. The signed coordinate axes have
eight members; four pairs are antipodal and the other twenty-four are orthogonal, at angle
`2 (π/4)`; they cover every unit target at height `1/2`. Their miss probabilities are at most
`m5` and `m8` of the specification. -/
namespace CapBody.TwoFrames
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-! ### Regular simplex -/

private theorem cos_two_beta : cos (2*beta) = -(1:ℝ)/4 := by
  rw [show 2*beta = arccos (-(1:ℝ)/4) by unfold beta; ring]
  exact cos_arccos (by norm_num) (by norm_num)

/-- All twenty ordered pairs of distinct simplex vertices are at angle `2 beta`. -/
theorem simplex_pairData : PairData simplex beta (Finset.univ : Finset (Fin 5)).offDiag where
  unit := simplex_unit
  sub := subset_rfl
  anti := by simp
  sep := by
    intro ij hij
    rw [simplex_gram,if_neg (Finset.mem_offDiag.mp hij).2.2,cos_two_beta]

theorem simplex_pairs_card : (Finset.univ : Finset (Fin 5)).offDiag.card = 2*10 := by decide

/-- Five directions, ten pairs, half-separation `beta`, clip `arctan (5/2)`, strict test `1/4`. -/
theorem simplex_miss_le (σ : Measure S3) [IsProbabilityMeasure σ] (polar : PolarLaw σ)
    (disk : DiskProjectionLaw σ) {r : ℝ} (hr : r ∈ Icc 0 (π/2)) :
    σ.real (frameMissed simplex r) ≤ m5 r :=
  frame_miss_le σ polar disk simplex_pairData lens_beta_range.1 lens_beta_range.2 (Fintype.card_fin 5)
    simplex_pairs_card (arctan_nonneg.mpr (by norm_num)) (fun _ hz => simplex_cover hz) hr

/-! ### Signed coordinate axes -/

/-- The eight signed coordinate vectors `±eᵢ`; `true` is the positive sign. -/
def axes (k : Fin 4 × Bool) : E := (if k.2 then (1:ℝ) else -1) • EuclideanSpace.single k.1 (1:ℝ)

theorem axes_inner (k : Fin 4 × Bool) (z : E) :
    ⟪axes k,z⟫_ℝ = (if k.2 then (1:ℝ) else -1) * z k.1 := by
  obtain ⟨i,a⟩ := k
  cases a <;> simp [axes,EuclideanSpace.inner_single_left]

theorem axes_apply (k : Fin 4 × Bool) (i : Fin 4) :
    axes k i = (if k.2 then (1:ℝ) else -1) * (if i = k.1 then 1 else 0) := by
  obtain ⟨j,a⟩ := k
  cases a <;> by_cases h : i = j <;> simp [axes,h]

theorem axes_gram (k l : Fin 4 × Bool) : ⟪axes k,axes l⟫_ℝ =
    (if k.2 then (1:ℝ) else -1) * ((if l.2 then (1:ℝ) else -1) * (if k.1 = l.1 then 1 else 0)) := by
  rw [axes_inner,axes_apply]

theorem axes_unit (k : Fin 4 × Bool) : ‖axes k‖ = 1 := by
  have h := axes_gram k k
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at h
  have h1 : ‖axes k‖^2 = 1 := by rw [h]; split <;> norm_num
  nlinarith [norm_nonneg (axes k)]

/-- Some coordinate of a unit vector has absolute value at least `1/2`: a closed cover. -/
theorem axes_cover {z : E} (hz : ‖z‖ = 1) : ∃ k, (1:ℝ)/2 ≤ ⟪axes k,z⟫_ℝ := by
  by_contra! h
  have hsq : z 0^2 + z 1^2 + z 2^2 + z 3^2 = 1 := by
    have e := EuclideanSpace.real_norm_sq_eq z
    rw [hz] at e; simp only [Fin.sum_univ_four] at e; linarith
  have hb (i : Fin 4) : z i^2 < 1/4 := by
    have hp := h (i,true); have hn := h (i,false)
    rw [axes_inner] at hp hn
    simp only [if_true,Bool.false_eq_true,if_false] at hp hn
    nlinarith
  linarith [hb 0,hb 1,hb 2,hb 3]

/-- The forty-eight ordered pairs of signed axes along two different coordinates. -/
def axesPairs : Finset ((Fin 4 × Bool) × (Fin 4 × Bool)) :=
  (Finset.univ : Finset (Fin 4 × Bool)).offDiag.filter (fun kl => kl.1.1 ≠ kl.2.1)

theorem axesPairs_card : axesPairs.card = 2*24 := by decide

/-- Pairs along one coordinate are antipodal; pairs along two coordinates are orthogonal. -/
theorem axes_pairData : PairData axes (π/4) axesPairs where
  unit := axes_unit
  sub := Finset.filter_subset ..
  anti := by
    rintro ⟨⟨i,a⟩,⟨j,c⟩⟩ h
    obtain ⟨hoff,hnp⟩ := Finset.mem_sdiff.mp h
    have hne : (i,a) ≠ (j,c) := (Finset.mem_offDiag.mp hoff).2.2
    have hij : i = j := by
      by_contra hij
      exact hnp (Finset.mem_filter.mpr ⟨hoff,hij⟩)
    subst hij
    have hac : a ≠ c := fun e => hne (by rw [e])
    cases a <;> cases c <;> simp_all [axes]
  sep := by
    rintro ⟨k,l⟩ h
    have hkl : k.1 ≠ l.1 := (Finset.mem_filter.mp h).2
    rw [axes_gram,if_neg hkl,show 2*(π/4) = π/2 by ring,cos_pi_div_two]; ring

/-- Eight directions, twenty-four pairs, half-separation `π/4`, clip `arctan (7/5)`,
strict test `1/2`. -/
theorem axes_miss_le (σ : Measure S3) [IsProbabilityMeasure σ] (polar : PolarLaw σ)
    (disk : DiskProjectionLaw σ) {r : ℝ} (hr : r ∈ Icc 0 (π/2)) :
    σ.real (frameMissed axes r) ≤ m8 r :=
  frame_miss_le σ polar disk axes_pairData (by positivity) (by linarith [pi_pos])
    (by simp) axesPairs_card (arctan_nonneg.mpr (by norm_num)) (fun _ hz => axes_cover hz) hr

#print axioms simplex_miss_le
#print axioms axes_miss_le
end
end CapBody.TwoFrames
