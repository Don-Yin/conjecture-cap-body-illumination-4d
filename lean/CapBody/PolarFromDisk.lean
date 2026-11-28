import CapBody.DiskProjection
import CapBody.SphereAnalysis
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A vertical chord of the unit disk has length `2 √(1-x²)`. After `x = cos a`
this gives the polar integration identity, including both endpoint caps. -/
namespace CapBody
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

private theorem disk_box {x y : ℝ} (h : x^2 + y^2 ≤ 1) :
    x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y,
    sq_nonneg (x+1), sq_nonneg (x-1), sq_nonneg (y+1), sq_nonneg (y-1)]

private theorem disk_chord {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    x^2 + y^2 ≤ 1 ↔ y ∈ Icc (-√(1-x^2)) (√(1-x^2)) := by
  have h : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith [hx.1])]
  constructor
  · intro hy; exact abs_le.mp (abs_le_sqrt (by linarith))
  · intro hy
    have := (sq_le_sq₀ (abs_nonneg y) (sqrt_nonneg _)).2 (abs_le.mpr hy)
    rw [sq_abs, sq_sqrt h] at this; linarith

/-- Fubini on the disk cut by a vertical half-plane, for any continuous test function. -/
theorem disk_first_slice {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ p in {p : ℝ × ℝ | c ≤ p.1}, f p.1 ∂diskMeasure) =
    (1/π) * ∫ x in c..1, (2 * √(1-x^2)) * f x := by
  classical
  let H := {p : ℝ × ℝ | c ≤ p.1}
  let D := {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ 1}
  let W := H ∩ D
  let F : ℝ × ℝ → ℝ := fun p => f p.1
  have hmH : MeasurableSet H := measurableSet_le measurable_const measurable_fst
  have hmD : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hm : MeasurableSet W := hmH.inter hmD
  have hsub : W ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp => disk_box hp.2
  have hi : IntegrableOn F W volume :=
    ((hf.comp continuous_fst).continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have he (x : ℝ) : (∫ y : ℝ, W.indicator F (x,y)) =
      (Icc c 1).indicator (fun s => 2 * √(1-s^2) * f s) x := by
    by_cases hx : x ∈ Icc c 1
    · have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨hc.1.trans hx.1,hx.2⟩
      have hsec (y : ℝ) : (x,y) ∈ W ↔ y ∈ Icc (-√(1-x^2)) (√(1-x^2)) := by
        change c ≤ x ∧ x^2+y^2 ≤ 1 ↔ _; simp only [hx.1,true_and,disk_chord hx']
      have hw (y : ℝ) : W.indicator F (x,y) =
          (Icc (-√(1-x^2)) (√(1-x^2))).indicator (fun _ => f x) y := by
        by_cases hy : (x,y) ∈ W
        · rw [indicator_of_mem hy,indicator_of_mem ((hsec y).mp hy)]
        · rw [indicator_of_notMem hy,indicator_of_notMem (fun h => hy ((hsec y).mpr h))]
      simp_rw [hw]; rw [indicator_of_mem hx,integral_indicator measurableSet_Icc,setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith [sqrt_nonneg (1-x^2)]),smul_eq_mul]; ring
    · have ho (y : ℝ) : (x,y) ∉ W := fun h => hx ⟨h.1,(disk_box h.2).1.2⟩
      simp [indicator_of_notMem, hx, ho]
  change (∫ p in H, F p ∂(ENNReal.ofReal (1/π) • volume.restrict D)) = _
  rw [Measure.restrict_smul,Measure.restrict_restrict hmH,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  change (∫ p in W, F p) = _
  rw [← integral_indicator hm,Measure.volume_eq_prod ℝ ℝ,integral_prod _ (hi.integrable_indicator hm)]
  simp_rw [he]; rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hc.2]

private theorem orthogonal_unit {v : E} (hv : ‖v‖ = 1) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪v,w⟫_ℝ = 0 := by
  let w : E := !₂[-v 1,v 0,-v 3,v 2]
  have hh : ‖w‖^2 = ‖v‖^2 := by simp [EuclideanSpace.real_norm_sq_eq,w,Fin.sum_univ_succ]; ring
  rw [hv] at hh
  refine ⟨w,by nlinarith [norm_nonneg w],?_⟩
  simp [w,PiLp.inner_apply,Fin.sum_univ_succ]; ring

/-- The polar hypothesis follows from the common planar projection, including t=0 and t=π. -/
theorem polar_of_disk {σ : Measure S3} (disk : DiskProjectionLaw σ) : PolarLaw σ := by
  intro v hv t ht f hf
  obtain ⟨w,hw,ho⟩ := orthogonal_unit hv
  let H := {p : ℝ × ℝ | cos t ≤ p.1}
  let G : ℝ → ℝ := fun x => 2 * √(1-x^2) * f x
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hcoord : Continuous (planeCoords v w) := by unfold planeCoords; fun_prop
  have hm : MeasurableSet H := measurableSet_le measurable_const measurable_fst
  have hmap := setIntegral_map (μ := σ) (g := planeCoords v w) (f := fun p : ℝ × ℝ => f p.1) hm
    (hf.comp continuous_fst).aestronglyMeasurable hcoord.aemeasurable
  rw [disk v w hv hw ho] at hmap
  change (∫ z in (planeCoords v w) ⁻¹' H, f (planeCoords v w z).1 ∂σ) = _
  rw [← hmap,disk_first_slice ⟨neg_one_le_cos _,cos_le_one _⟩ f hf]
  have sub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := t) (f := cos)
    (f' := fun a => -sin a) (g := G) (fun a _ => hasDerivAt_cos a) continuous_sin.neg.continuousOn hG
  rw [cos_zero,intervalIntegral.integral_symm (cos t) 1] at sub
  change (1/π) * (∫ x in cos t..1, G x) = _
  rw [← neg_eq_iff_eq_neg.mpr sub,← intervalIntegral.integral_neg,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro a ha
  rw [uIcc_of_le ht.1] at ha
  have hsin := sin_nonneg_of_nonneg_of_le_pi ha.1 (ha.2.trans ht.2)
  have hsq : 1 - cos a ^ 2 = sin a ^ 2 := by linarith [sin_sq_add_cos_sq a]
  simp only [Function.comp_apply,G,hsq,sqrt_sq hsin]; ring

#print axioms disk_first_slice
#print axioms polar_of_disk
end
end CapBody
