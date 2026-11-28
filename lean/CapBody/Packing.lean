import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A pointwise packing inequality in any real inner-product space. -/
namespace CapBody
open scoped InnerProductSpace

/-- The angular separation bound factors after truncating radii at the complementary angle.
`c,s` are cosine and sine, with `3s ≥ 2c` on the retained interval. -/
theorem separationFactor {c₁ s₁ c₂ s₂ : ℝ} (h₁ : 0 ≤ 3*s₁ - 2*c₁) (h₂ : 0 ≤ 3*s₂ - 2*c₂) :
    c₁*c₂ - s₁*s₂ ≤ ((3*c₁ - 2*s₁) / √5) * ((3*c₂ - 2*s₂) / √5) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have h := mul_nonneg h₁ h₂
  linarith only [h]

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gramBound (s : Finset ι) (x : ι → E) (w b : ι → ℝ)
    (hx : ∀ i ∈ s, ‖x i‖ = 1) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hxy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≤ b i * b j) :
    ⟪∑ i ∈ s, w i • x i, ∑ i ∈ s, w i • x i⟫_ℝ ≤
        (∑ i ∈ s, w i * b i)^2 + ∑ i ∈ s, (w i)^2 * (1 - (b i)^2) := by
  let diag (i : ι) := (w i)^2 * (1 - (b i)^2)
  have entry (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      w i * (w j * ⟪x i, x j⟫_ℝ) ≤ (w i * b i) * (w j * b j) + if j = i then diag i else 0 := by
    by_cases hij : j = i
    · subst j
      simp only [if_true, real_inner_self_eq_norm_sq, hx i hi, one_pow, mul_one, diag]
      apply le_of_eq; ring
    · simp only [if_neg hij, add_zero]
      have h := mul_le_mul_of_nonneg_left (hxy i hi j hj (Ne.symm hij)) (mul_nonneg (hw i hi) (hw j hj))
      linarith only [h]
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, w i * (w j * ⟪x i, x j⟫_ℝ) := by
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      rw [real_inner_comm (x j) (x i)]
    _ ≤ ∑ i ∈ s, ((w i * b i) * (∑ j ∈ s, w j * b j) + diag i) := by
      apply Finset.sum_le_sum; intro i hi
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hi] using (Finset.sum_le_sum (entry i hi))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, sq]

/-- On any subset with nonnegative projections onto `z`, the sum of the excesses is ≤ 1.
Choose precisely those with `⟪xᵢ,z⟫ > bᵢ ≥ 0` to get the nonnegative packing weights. -/
theorem pointwiseGauge (s : Finset ι) (x : ι → E) (z : E) (b : ι → ℝ)
    (hz : ‖z‖ = 1) (hx : ∀ i ∈ s, ‖x i‖ = 1)
    (hb : ∀ i ∈ s, b i ^ 2 < 1) (hm : ∀ i ∈ s, 0 ≤ ⟪x i, z⟫_ℝ)
    (hxy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≤ b i * b j) :
    (∑ i ∈ s, (⟪x i, z⟫_ℝ ^ 2 - b i ^ 2) / (1 - b i ^ 2)) ≤ 1 := by
  let m (i : ι) := ⟪x i, z⟫_ℝ
  let d (i : ι) := 1 - b i^2
  let w (i : ι) := m i / d i
  let S := ∑ i ∈ s, m i^2 / d i
  let U := ∑ i ∈ s, b i^2 / d i
  have hd (i) (hi : i ∈ s) : 0 < d i := sub_pos.mpr (hb i hi)
  have hw (i) (hi : i ∈ s) : 0 ≤ w i := div_nonneg (hm i hi) (hd i hi).le
  have hS : 0 ≤ S := Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hd i hi).le
  have hU : 0 ≤ U := Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hd i hi).le
  have hproj : ⟪∑ i ∈ s, w i • x i, z⟫_ℝ = S := by
    simp only [sum_inner, real_inner_smul_left, S]
    apply Finset.sum_congr rfl; intro i _; change m i / d i * m i = _; ring
  have hdiag : (∑ i ∈ s, w i^2 * (1 - b i^2)) = S := by
    apply Finset.sum_congr rfl; intro i hi
    change (m i / d i)^2 * d i = m i^2 / d i
    field_simp [(hd i hi).ne']
  have hg := gramBound s x w b hx hw hxy
  rw [hdiag] at hg
  have hp := real_inner_mul_inner_self_le (∑ i ∈ s, w i • x i) z
  rw [hproj, real_inner_self_eq_norm_sq z, hz, one_pow, mul_one] at hp
  have hcs : (∑ i ∈ s, w i * b i)^2 ≤ S * U := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    · intro i hi; exact div_nonneg (sq_nonneg _) (hd i hi).le
    · intro i hi; exact div_nonneg (sq_nonneg _) (hd i hi).le
    · intro i _; dsimp only [w]; apply le_of_eq; ring
  have hfinal : S - U ≤ 1 := by
    rcases hS.eq_or_lt with he | hpos
    · linarith
    · have h : S * S ≤ S * (1 + U) := by linarith only [hp.trans hg, hcs]
      have := (mul_le_mul_iff_right₀ hpos).mp h
      linarith
  simpa only [sub_div, Finset.sum_sub_distrib, S, U, m, d] using hfinal

/-- Zero weight outside the cap of enlarged directions; inside, use the excess squared projection. -/
noncomputable def score (b m : ℝ) : ℝ := if b < m then (m^2 - b^2) / (1 - b^2) else 0

theorem sumScores (s : Finset ι) (x : ι → E) (z : E) (b : ι → ℝ)
    (hz : ‖z‖ = 1) (hx : ∀ i ∈ s, ‖x i‖ = 1) (hb₀ : ∀ i ∈ s, 0 ≤ b i)
    (hb : ∀ i ∈ s, b i^2 < 1)
    (hxy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≤ b i * b j) :
    (∑ i ∈ s, score (b i) ⟪x i, z⟫_ℝ) ≤ 1 := by
  let t := s.filter (fun i => b i < ⟪x i, z⟫_ℝ)
  have h := pointwiseGauge t x z b hz
    (fun i hi => hx i (Finset.mem_filter.mp hi).1)
    (fun i hi => hb i (Finset.mem_filter.mp hi).1)
    (fun i hi => (hb₀ i (Finset.mem_filter.mp hi).1).trans (Finset.mem_filter.mp hi).2.le)
    (fun i hi j hj => hxy i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
  simpa only [t, Finset.sum_filter, score] using h

#print axioms sumScores
#print axioms separationFactor
#print axioms pointwiseGauge
end CapBody
