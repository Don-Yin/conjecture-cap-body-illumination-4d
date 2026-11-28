import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod

/-! Slicing four-dimensional volume by the first complex coordinate and the squared
radius. Each plane of the second complex coordinate contributes a constant density
in the squared radius, so no angular parameterization at its origin is needed. -/
namespace CapBody.UniformDisk
open Set MeasureTheory Metric
open scoped ENNReal Pointwise
noncomputable section

/-- Area of the complex plane pushed forward by a translated squared norm. -/
theorem shiftedNormSq_map (c : ℝ) :
    Measure.map (fun z : ℂ ↦ c + ‖z‖ ^ 2) volume =
      ENNReal.ofReal Real.pi • volume.restrict (Ici c) := by
  let μ : Measure ℝ := Measure.map (fun z : ℂ ↦ c + ‖z‖ ^ 2) volume
  let ν : Measure ℝ := ENNReal.ofReal Real.pi • volume.restrict (Ici c)
  have hν (b : ℝ) : ν (Iic b) = ENNReal.ofReal Real.pi * ENNReal.ofReal (b - c) := by
    dsimp only [ν]
    rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, inter_comm,
      Ici_inter_Iic, Real.volume_Icc, smul_eq_mul]
  have hμ (b : ℝ) : μ (Iic b) = ν (Iic b) := by
    rw [hν, show μ (Iic b) = volume ((fun z : ℂ ↦ c + ‖z‖ ^ 2) ⁻¹' Iic b) from
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    by_cases h : 0 ≤ b - c
    · have he : (fun z : ℂ ↦ c + ‖z‖ ^ 2) ⁻¹' Iic b = closedBall 0 (Real.sqrt (b-c)) := by
        ext z
        simp only [mem_preimage, mem_Iic, mem_closedBall, dist_zero_right]
        rw [Real.le_sqrt (norm_nonneg _) h]; constructor <;> intro _ <;> linarith
      rw [he, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) _,
        Real.sq_sqrt h, mul_comm]; simp [← NNReal.coe_real_pi]
    · have he : (fun z : ℂ ↦ c + ‖z‖ ^ 2) ⁻¹' Iic b = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro z hz
        change c + ‖z‖ ^ 2 ≤ b at hz; nlinarith [sq_nonneg ‖z‖]
      simp [he, ENNReal.ofReal_of_nonpos (le_of_not_ge h)]
  have hfin (b : ℝ) : ν (Iic b) ≠ ∞ := by rw [hν]; finiteness
  apply Measure.ext_of_Ioc' μ ν
  · intro a b _; apply ne_top_of_le_ne_top (hfin b)
    exact (measure_mono Ioc_subset_Iic_self).trans_eq (hμ b)
  · intro a b hab
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic
      (by rw [hμ]; exact hfin a), measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic
      (hfin a), hμ, hμ]

def energy (p : ℂ × ℂ) : ℝ := ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

private theorem meas_energy : Measurable energy := by unfold energy; fun_prop

/-- Four-dimensional volume in first-coordinate / squared-radius coordinates. -/
theorem fst_energy_map :
    Measure.map (fun p : ℂ × ℂ ↦ (p.1, energy p)) volume =
      ENNReal.ofReal Real.pi • volume.restrict {p : ℂ × ℝ | ‖p.1‖ ^ 2 ≤ p.2} := by
  let f := fun p : ℂ × ℂ ↦ (p.1, energy p)
  have hf : Measurable f := measurable_fst.prodMk meas_energy
  have hep : MeasurableSet {p : ℂ × ℝ | ‖p.1‖ ^ 2 ≤ p.2} :=
    measurableSet_le (by fun_prop) measurable_snd
  ext s hs
  rw [Measure.map_apply hf hs, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    Measure.volume_eq_prod ℂ ℂ, Measure.prod_apply (hf hs), Measure.volume_eq_prod ℂ ℝ,
    Measure.prod_apply (hs.inter hep), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro x
  let a := Prod.mk x ⁻¹' s
  have ha : MeasurableSet a := measurable_prodMk_left hs
  change volume ((fun y : ℂ ↦ ‖x‖^2 + ‖y‖^2) ⁻¹' a) =
    ENNReal.ofReal Real.pi * volume (a ∩ Ici (‖x‖^2))
  rw [← Measure.map_apply (by fun_prop) ha, shiftedNormSq_map, Measure.smul_apply,
    smul_eq_mul, Measure.restrict_apply ha]

/-- The punctured radial cone testing membership of the first normalized coordinate in `s`. -/
def conePatch (s : Set ℂ) : Set (ℂ × ℂ) :=
  {p | energy p ∈ Ioo 0 1 ∧ (Real.sqrt (energy p))⁻¹ • p.1 ∈ s}

private def sliceTest (s : Set ℂ) : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Ioo 0 1 ∧ (Real.sqrt p.2)⁻¹ • p.1 ∈ s}

private theorem measurableSet_sliceTest {s : Set ℂ} (hs : MeasurableSet s) :
    MeasurableSet (sliceTest s) :=
  (measurable_snd measurableSet_Ioo).inter ((show Measurable
    (fun p : ℂ × ℝ ↦ (Real.sqrt p.2)⁻¹ • p.1) by fun_prop) hs)

theorem measurableSet_conePatch {s : Set ℂ} (hs : MeasurableSet s) : MeasurableSet (conePatch s) :=
  (measurable_fst.prodMk meas_energy) (measurableSet_sliceTest hs)

private theorem slice_at {t : ℝ} (ht : t ∈ Ioo 0 1) (s : Set ℂ) :
    (fun x : ℂ ↦ (x,t)) ⁻¹' (sliceTest s ∩ {p : ℂ × ℝ | ‖p.1‖^2 ≤ p.2}) =
      Real.sqrt t • (s ∩ closedBall 0 1) := by
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  ext x
  change (t ∈ Ioo 0 1 ∧ (Real.sqrt t)⁻¹ • x ∈ s) ∧ ‖x‖ ^ 2 ≤ t ↔ _
  rw [← Real.le_sqrt (norm_nonneg _) ht.1.le, mem_smul_set]
  constructor
  · rintro ⟨⟨_,hx⟩, hn⟩
    refine ⟨_,⟨hx, ?_⟩,smul_inv_smul₀ hr.ne' _⟩
    rw [mem_closedBall, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr hr.le),
      ← div_eq_inv_mul, div_le_one hr]; exact hn
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    rw [inv_smul_smul₀ hr.ne', norm_smul_of_nonneg hr.le]
    rw [mem_closedBall, dist_zero_right] at hy'
    exact ⟨⟨ht,hy⟩,by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hy')]⟩

private theorem integral_energy :
    ∫⁻ t : ℝ in Ioo 0 1, ENNReal.ofReal t = ENNReal.ofReal (1 / 2) := by
  have hi : IntegrableOn (fun t : ℝ ↦ t) (Ioc 0 1) volume :=
    (continuous_id.intervalIntegrable 0 1).1
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
    with t ht using ht.1.le

/-- Exact four-dimensional cone volume for any planar Borel test set, including
sets meeting the boundary of the disk. -/
theorem volume_conePatch {s : Set ℂ} (hs : MeasurableSet s) :
    volume (conePatch s) = ENNReal.ofReal (Real.pi / 2) * volume (s ∩ closedBall 0 1) := by
  let a := sliceTest s ∩ {p : ℂ × ℝ | ‖p.1‖ ^ 2 ≤ p.2}
  have ha : MeasurableSet a := (measurableSet_sliceTest hs).inter
    (measurableSet_le (by fun_prop) measurable_snd)
  have h : volume (conePatch s) = ENNReal.ofReal Real.pi * volume a := by
    change volume ((fun p : ℂ × ℂ ↦ (p.1, energy p)) ⁻¹' sliceTest s) = _
    rw [← Measure.map_apply (measurable_fst.prodMk meas_energy) (measurableSet_sliceTest hs),
      fst_energy_map, Measure.smul_apply, Measure.restrict_apply (measurableSet_sliceTest hs),
      smul_eq_mul]
  have e (t : ℝ) : volume ((fun x : ℂ ↦ (x,t)) ⁻¹' a) =
      (Ioo 0 1).indicator (fun r ↦ ENNReal.ofReal r * volume (s ∩ closedBall 0 1)) t := by
    by_cases ht : t ∈ Ioo 0 1
    · rw [indicator_of_mem ht, show (fun x : ℂ ↦ (x,t)) ⁻¹' a = _ from slice_at ht s,
        Measure.addHaar_smul_of_nonneg volume (Real.sqrt_nonneg _), Complex.finrank_real_complex,
        Real.sq_sqrt ht.1.le]
    · have he : (fun x : ℂ ↦ (x,t)) ⁻¹' a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; exact fun x hx ↦ ht hx.1.1
      rw [he, measure_empty, indicator_of_notMem ht]
  rw [h, Measure.volume_eq_prod ℂ ℝ, Measure.prod_apply_symm ha, lintegral_congr e,
    lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ (by fun_prop), integral_energy,
    ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le]; ring_nf

end
end CapBody.UniformDisk
