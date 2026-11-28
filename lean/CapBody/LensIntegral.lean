import CapBody.SphereAnalysis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Evaluate exactly the one-dimensional integral in arXiv:2510.25968v3 (4), n=4.
No numerical quadrature and no assumption on the optimizer are used in this conversion. -/
namespace CapBody
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

private def primitive (c b r : ℝ) := (r^2*(arccos (c/r)-b)-c*√(r^2-c^2))/π
private def integrand (c b r : ℝ) := (2/π)*(arccos (c/r)-b)*r

private theorem deriv_primitive {c r : ℝ} (b : ℝ) (hc : 0 ≤ c) (hcr : c < r) :
    HasDerivAt (primitive c b) (integrand c b r) r := by
  have hr := hc.trans_lt hcr
  have hq : 0 < r^2-c^2 := by nlinarith [mul_pos (sub_pos.mpr hcr) (by linarith : 0 < r+c)]
  have hz : 0 < √(r^2-c^2) := Real.sqrt_pos.mpr hq
  have hratio : c/r < 1 := (div_lt_one hr).mpr hcr
  have he : √(1-(c/r)^2) = √(r^2-c^2)/r := by
    rw [show 1-(c/r)^2 = (r^2-c^2)/r^2 by field_simp, Real.sqrt_div hq.le, Real.sqrt_sq hr.le]
  have hd := (hasDerivAt_arccos (by linarith [div_nonneg hc hr.le] : c/r ≠ -1) hratio.ne).comp r
    ((hasDerivAt_const r c).div (hasDerivAt_id r) hr.ne')
  have hd' := (((hasDerivAt_id r).pow 2).mul (hd.sub_const b)).sub
    (((((hasDerivAt_id r).pow 2).sub_const (c^2)).sqrt hq.ne').const_mul c)
  convert hd'.div_const π using 1 <;> try rfl
  simp [integrand, Function.comp_apply, he]; field_simp; ring

/-- The actual lens integral for any 0 < b < y ≤ π/2, not just the 73 upper endpoints. -/
theorem eval_lens {b y : ℝ} (hb : 0 < b) (hy : b < y) (hr : y ≤ π/2) :
    (∫ r in cos y / cos b..1, (2/π)*(arccos (cos y/r)-b)*r) =
      (y-b-cos y*sin y+(cos y)^2*tan b)/π := by
  have hb' : b < π/2 := hy.trans_le hr
  have hcb : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hb'⟩
  have hs : 0 ≤ sin b := sin_nonneg_of_mem_Icc ⟨hb.le,by linarith [pi_pos]⟩
  have hb1 : cos b < 1 := by simpa using cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0) (by linarith [pi_pos] : b ≤ π) hb
  rcases hr.eq_or_lt with e | hy'
  · subst y
    simp only [cos_pi_div_two,zero_div,arccos_zero,sin_pi_div_two,mul_one,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    rw [intervalIntegral.integral_const_mul,integral_id]; ring
  have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hy'⟩
  have hab : cos y / cos b ≤ 1 := (div_le_one hcb).mpr (cos_le_cos_of_nonneg_of_le_pi hb.le (by linarith [pi_pos]) hy.le)
  have hlo : cos y < cos y / cos b := (lt_div_iff₀ hcb).mpr (by nlinarith [mul_pos hc (sub_pos.mpr hb1)])
  have hd (x : ℝ) (hx : x ∈ uIcc (cos y/cos b) 1) := deriv_primitive b hc.le (hlo.trans_le ((uIcc_of_le hab) ▸ hx).1)
  have hint : IntervalIntegrable (integrand (cos y) b) volume (cos y/cos b) 1 := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_of_forall_continuousAt fun x hx => ?_)
    have hpos : 0 < x := hc.trans (hlo.trans_le ((uIcc_of_le hab) ▸ hx).1)
    unfold integrand; fun_prop (disch := exact hpos.ne')
  change (∫ x in cos y/cos b..1, integrand (cos y) b x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hrat : cos y / (cos y/cos b) = cos b := by field_simp
  have hsqr : √((cos y/cos b)^2-(cos y)^2) = cos y * tan b := by
    rw [tan_eq_sin_div_cos, ← Real.sqrt_sq (mul_nonneg hc.le (div_nonneg hs hcb.le))]
    congr 1; field_simp; linarith only [sin_sq_add_cos_sq b]
  simp only [primitive,one_pow,one_mul,div_one,arccos_cos (hb.trans hy).le (by linarith [pi_pos] : y ≤ π),
    ← sin_eq_sqrt_one_sub_cos_sq (hb.trans hy).le (by linarith [pi_pos] : y ≤ π),hrat,
    arccos_cos hb.le (by linarith [pi_pos] : b ≤ π),hsqr]
  ring

/-- Geometric input left external: the *integral* version of Lemma 5. -/
def LensIntegralLaw (σ : Measure S3) : Prop := ∀ i j : Fin 5, i < j → ∀ t ∈ Ioc beta (π/2),
  σ.real (closedCap (simplex i) t ∩ closedCap (simplex j) t) =
    ∫ r in cos t/cos beta..1, (2/π)*(arccos (cos t/r)-beta)*r

theorem lens_of_integral {σ : Measure S3} (h : LensIntegralLaw σ) : LensLaw σ := by
  intro i j hij t ht; rw [h i j hij t ht,lens4,if_neg (not_le.mpr ht.1)]
  exact eval_lens (by dsimp [beta]; exact div_pos (arccos_pos.mpr (by norm_num)) (by norm_num)) ht.1 ht.2

#print axioms eval_lens
#print axioms lens_of_integral
end
end CapBody
