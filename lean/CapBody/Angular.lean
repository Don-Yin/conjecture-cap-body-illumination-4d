import CapBody.Mean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace CapBody
open Real MeasureTheory
open scoped InnerProductSpace

noncomputable def height (t : ℝ) := max 0 ((3 * cos t - 2 * sin t) / √5)

private theorem factorClipped {c s c' s' : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hc' : 0 ≤ c') (hs' : 0 ≤ s')
    (ht : 0 ≤ 3*s - 2*c) (ht' : 0 ≤ 3*s' - 2*c') :
    c*c' - s*s' ≤ max 0 ((3*c-2*s)/√5) * max 0 ((3*c'-2*s')/√5) := by
  have bound : 0 ≤ max 0 ((3*c-2*s)/√5) * max 0 ((3*c'-2*s')/√5) :=
    mul_nonneg (le_max_left ..) (le_max_left ..)
  by_cases h : 0 ≤ 3*c - 2*s
  · by_cases h' : 0 ≤ 3*c' - 2*s'
    · rw [max_eq_right (div_nonneg h (sqrt_nonneg _)), max_eq_right (div_nonneg h' (sqrt_nonneg _))]
      exact separationFactor ht ht'
    · apply le_trans _ bound
      linarith only [mul_nonneg hc (le_of_lt (sub_pos.mpr (show 3*c' < 2*s' by linarith))), mul_nonneg hs' ht]
  · apply le_trans _ bound
    linarith only [mul_nonneg hc' (le_of_lt (sub_pos.mpr (show 3*c < 2*s by linarith))), mul_nonneg hs ht']

/-- The averaged packing inequality for separated spherical caps above the threshold `tan φ ≥ 2/3`. -/
theorem separatedMean {ι E Ω : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι)
    (x : ι → E) (Z : Ω → E) (φ : ι → ℝ) (hz : ∀ z, ‖Z z‖ = 1) (hx : ∀ i ∈ s, ‖x i‖ = 1)
    (hφ : ∀ i ∈ s, arctan (2/3) ≤ φ i ∧ φ i < π/2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≤ cos (φ i + φ j))
    (hint : ∀ i ∈ s, Integrable (fun z => score (height (φ i)) ⟪x i, Z z⟫_ℝ) μ) :
    (∑ i ∈ s, ∫ z, score (height (φ i)) ⟪x i, Z z⟫_ℝ ∂μ) ≤ 1 := by
  have hcut : 0 ≤ arctan (2/3) := arctan_nonneg.mpr (by norm_num)
  have hc (i) (hi : i ∈ s) : 0 < cos (φ i) := cos_pos_of_mem_Ioo ⟨by linarith [(hφ i hi).1, pi_pos], (hφ i hi).2⟩
  have hs (i) (hi : i ∈ s) : 0 ≤ sin (φ i) :=
    sin_nonneg_of_mem_Icc ⟨hcut.trans (hφ i hi).1, by linarith [(hφ i hi).2, pi_pos]⟩
  have ht (i) (hi : i ∈ s) : 0 ≤ 3 * sin (φ i) - 2 * cos (φ i) := by
    have h := strictMonoOn_tan.monotoneOn ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
      ⟨by linarith [(hφ i hi).1, pi_pos], (hφ i hi).2⟩ (hφ i hi).1
    rw [tan_arctan, tan_eq_sin_div_cos] at h
    have := (le_div_iff₀ (hc i hi)).mp h
    linarith
  apply meanPacking μ s x Z (fun i => height (φ i)) hz hx (fun _ _ => le_max_left ..) _ _ hint
  · intro i hi
    have hn : 3*cos (φ i) - 2*sin (φ i) < √5 := by
      have hroot : (2:ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith [ht i hi, cos_le_one (φ i)]
    have hm : height (φ i) < 1 := max_lt (by norm_num) ((div_lt_one (by positivity)).mpr hn)
    have hd : 0 ≤ height (φ i) := le_max_left ..
    nlinarith [mul_pos (sub_pos.mpr hm) (show 0 < 1 + height (φ i) by linarith)]
  · intro i hi j hj hij
    have h := hsep i hi j hj hij
    rw [cos_add] at h
    exact h.trans (factorClipped (hc i hi).le (hs i hi) (hc j hj).le (hs j hj) (ht i hi) (ht j hj))

/-- If the mean number missed is ≤ 299/50, some orientation misses at most five. -/
theorem existsAtMostFive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Ω → ℕ) (hm : Integrable (fun z => (m z : ℝ)) μ)
    (he : ∫ z, (m z : ℝ) ∂μ ≤ 299 / 50) : ∃ z, m z ≤ 5 := by
  by_contra! h
  have hb : (6 : ℝ) ≤ ∫ z, (m z : ℝ) ∂μ := calc
    _ = ∫ _, (6 : ℝ) ∂μ := by simp
    _ ≤ _ := integral_mono (integrable_const _) hm fun z => by
      change (6 : ℝ) ≤ (m z : ℝ)
      exact (Nat.cast_le (α := ℝ)).mpr (show 6 ≤ m z from h z)
  linarith

#print axioms separatedMean
#print axioms existsAtMostFive
end CapBody
