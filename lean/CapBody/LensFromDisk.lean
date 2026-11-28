import CapBody.LensFromDiskGeometry
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Polar slices of a two-halfplane cut of a disk. All cut boundaries remain closed.
The polar coordinate change omits a null seam and the origin; the final replacement of
`Icc` by `Ioc` is only an almost-everywhere equality of radial measures. -/
namespace CapBody
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section

private theorem cutsAngle_nonneg {b q x : ℝ} (hb : 0 < b) (hb' : b < π/2) (hq : 0 ≤ q)
    (hx : x ∈ Icc 0 π) :
    (q ≤ cos b * cos x + sin b * sin x ∧ q ≤ cos b * cos x - sin b * sin x) ↔
      x ≤ arccos q - b := by
  have hcb := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos], hb'⟩)
  have hs := mul_nonneg (sin_nonneg_of_mem_Icc (show b ∈ Icc 0 π from ⟨hb.le, by linarith [pi_pos]⟩))
    (sin_nonneg_of_mem_Icc hx)
  constructor
  · rintro ⟨h₁,h₂⟩
    have hc : 0 ≤ cos x := by
      by_contra! h; linarith [mul_neg_of_pos_of_neg hcb h]
    have hx' := arccos_le_arccos hc
    rw [arccos_cos hx.1 hx.2,arccos_zero] at hx'
    have he := arccos_le_arccos (show q ≤ cos (b+x) by simpa [cos_add] using h₂)
    rw [arccos_cos (by linarith [hx.1]) (by linarith)] at he; linarith
  · intro h
    have hq' := arccos_pos.mp (show 0 < arccos q by linarith [hx.1])
    have he := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ b+x by linarith [hx.1])
      (arccos_le_pi q) (by linarith : b+x ≤ arccos q)
    rw [cos_arccos (by linarith) hq'.le,cos_add] at he; exact ⟨by linarith,he⟩

private theorem cutsAngle_iff {b q x : ℝ} (hb : 0 < b) (hb' : b < π/2) (hq : 0 ≤ q)
    (hx : x ∈ Ioo (-π) π) :
    (q ≤ cos b * cos x + sin b * sin x ∧ q ≤ cos b * cos x - sin b * sin x) ↔
      x ∈ Icc (-(arccos q-b)) (arccos q-b) := by
  rcases le_total 0 x with h | h
  · rw [cutsAngle_nonneg hb hb' hq (show x ∈ Icc 0 π from ⟨h,hx.2.le⟩)]
    constructor
    · intro hu; exact ⟨by linarith,hu⟩
    · exact fun hi => hi.2
  · have he := cutsAngle_nonneg hb hb' hq (show -x ∈ Icc 0 π from ⟨by linarith,by linarith [hx.1]⟩)
    simp only [cos_neg,sin_neg,mul_neg,← sub_eq_add_neg,sub_neg_eq_add] at he
    constructor
    · rintro ⟨h₁,h₂⟩; have hh := he.mp ⟨h₂,h₁⟩; exact ⟨by linarith,by linarith⟩
    · intro hθ; exact (he.mpr (by linarith [hθ.1])).symm

private theorem width_nonneg_iff {b c r : ℝ} (hb : 0 < b) (hb' : b < π/2) (hc : 0 ≤ c)
    (hr : 0 < r) : 0 ≤ arccos (c/r) - b ↔ c/cos b ≤ r := by
  have hcb := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hb'⟩)
  have hq := div_nonneg hc hr.le
  constructor
  · intro h
    have he := cos_le_cos_of_nonneg_of_le_pi hb.le (arccos_le_pi (c/r)) (by linarith : b ≤ arccos (c/r))
    rw [cos_arccos (by linarith) (arccos_pos.mp (by linarith : 0 < arccos (c/r))).le] at he
    exact (div_le_iff₀ hcb).mpr (by linarith [(div_le_iff₀ hr).mp he])
  · intro h
    have he := arccos_le_arccos (show c/r ≤ cos b from (div_le_iff₀ hr).mpr (by linarith [(div_le_iff₀ hcb).mp h]))
    rw [arccos_cos hb.le (by linarith [pi_pos])] at he; linarith

private abbrev lensRegion (b c : ℝ) : Set (ℝ × ℝ) :=
  lensCuts b c ∩ {p | p.1^2 + p.2^2 ≤ 1}

/-- A positive-radius slice is a *closed* arc; at the first touching radius its length is zero. -/
theorem mem_lensRegion_polar {b c r θ : ℝ} (hb : 0 < b) (hb' : b < π/2) (hc : 0 ≤ c)
    (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) :
    polarCoord.symm (r,θ) ∈ lensCuts b c ∩ {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ 1} ↔
      r ∈ Icc (c/cos b) 1 ∧ θ ∈ Icc (-(arccos (c/r)-b)) (arccos (c/r)-b) := by
  change (c ≤ cos b * (r*cos θ) + sin b * (r*sin θ) ∧
          c ≤ cos b * (r*cos θ) - sin b * (r*sin θ)) ∧ (r*cos θ)^2 + (r*sin θ)^2 ≤ 1 ↔ _
  have hsq : (r*cos θ)^2 + (r*sin θ)^2 = r^2 := by
    linear_combination r^2 * cos_sq_add_sin_sq θ
  rw [hsq,show (r^2 ≤ 1) ↔ r ≤ 1 by constructor <;> intro h <;> nlinarith [sq_nonneg (1-r)],
    show cos b * (r*cos θ) + sin b * (r*sin θ) = (cos b * cos θ + sin b * sin θ)*r by ring,
    show cos b * (r*cos θ) - sin b * (r*sin θ) = (cos b * cos θ - sin b * sin θ)*r by ring,
    ← div_le_iff₀ hr,← div_le_iff₀ hr,cutsAngle_iff hb hb' (div_nonneg hc hr.le) hθ]
  constructor
  · rintro ⟨⟨hl,hu⟩,h₁⟩; exact ⟨⟨(width_nonneg_iff hb hb' hc hr).mp (by linarith),h₁⟩,hl,hu⟩
  · rintro ⟨h₁,h₂⟩; exact ⟨h₂,h₁.2⟩

private theorem measurableSet_lensRegion (b c : ℝ) : MeasurableSet (lensRegion b c) :=
  (measurableSet_lensCuts ..).inter (measurableSet_le (by fun_prop) measurable_const)

private theorem angularSlice {b c r : ℝ} (hb : 0 < b) (hb' : b < π/2) (hc : 0 ≤ c) (hr : 0 < r) :
    (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r •
      (lensRegion b c).indicator 1 (polarCoord.symm (r,θ))) =
    (Icc (c/cos b) 1).indicator (fun r => ENNReal.ofReal (2*(arccos (c/r)-b)*r)) r := by
  classical
  let d := arccos (c/r)-b
  let f (θ : ℝ) := polarCoord.symm (r,θ)
  have hm : MeasurableSet (f ⁻¹' lensRegion b c) :=
    (measurableSet_lensRegion ..).preimage (by dsimp [f]; fun_prop)
  have hsub : Icc (-d) d ⊆ Ioo (-π) π := by
    intro θ hθ
    have hmax := arccos_le_pi_div_two.mpr (div_nonneg hc hr.le)
    have h₁ := hθ.1; have h₂ := hθ.2; dsimp [d] at h₁ h₂
    constructor <;> linarith [pi_pos]
  have he : (f ⁻¹' lensRegion b c) ∩ Ioo (-π) π =
      if r ∈ Icc (c/cos b) 1 then Icc (-d) d else ∅ := by
    ext θ
    by_cases hθ : θ ∈ Ioo (-π) π
    · have hh := mem_lensRegion_polar hb hb' hc hr hθ
      change (polarCoord.symm (r,θ) ∈ lensRegion b c ∧ θ ∈ Ioo (-π) π) ↔ _
      rw [hh]; by_cases h : r ∈ Icc (c/cos b) 1 <;> simp [h,d,hθ]
    · by_cases h : r ∈ Icc (c/cos b) 1 <;> simp [hθ,h,show θ ∉ Icc (-d) d from fun h' => hθ (hsub h')]
  change (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * (lensRegion b c).indicator 1 (f θ)) = _
  simp_rw [← Set.indicator_comp_right (f := f),Pi.one_comp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator_one hm,Measure.restrict_apply hm,he]
  by_cases h : r ∈ Icc (c/cos b) 1
  · rw [if_pos h,Set.indicator_of_mem h,Real.volume_Icc,← ENNReal.ofReal_mul hr.le]; congr 1; dsimp [d]; ring
  · simp [h]

/-- Normalized area of the Euclidean unit disk cut by the two closed halfplanes, including
height `c = 0`. No spherical assumption or regularity assumption on the radial integral. -/
theorem diskMeasure_lensCuts {b c : ℝ} (hb : 0 < b) (hb' : b < π/2) (hc : 0 ≤ c) (hc' : c ≤ cos b) :
    diskMeasure.real (lensCuts b c) =
      ∫ r in c/cos b..1, (2/π)*(arccos (c/r)-b)*r := by
  classical
  have hcb := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hb'⟩)
  have hlo := div_nonneg hc hcb.le
  have hle := (div_le_one hcb).mpr hc'
  let g (r : ℝ) := 2*(arccos (c/r)-b)*r
  have harea : volume (lensRegion b c) = ∫⁻ r in Ioc (c/cos b) 1, ENNReal.ofReal (g r) := by
    rw [← lintegral_indicator_one (measurableSet_lensRegion ..),← lintegral_comp_polarCoord_symm,
      polarCoord_target,Measure.volume_eq_prod,setLIntegral_prod]
    · rw [setLIntegral_congr_fun measurableSet_Ioi (fun r hr => angularSlice hb hb' hc hr),
        restrict_Ioi_eq_restrict_Ici,lintegral_indicator measurableSet_Icc,
        Measure.restrict_restrict_of_subset (show Icc (c/cos b) 1 ⊆ Ici 0 from fun r hr => hlo.trans hr.1),
        restrict_Ioc_eq_restrict_Icc]
    · exact (ENNReal.measurable_ofReal.comp measurable_fst |>.mul
        (((measurable_one.indicator (measurableSet_lensRegion ..))).comp continuous_polarCoord_symm.measurable)).aemeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (c/cos b) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hpos := hlo.trans_lt hr.1
    have hwidth := (width_nonneg_iff hb hb' hc hpos).mpr hr.1.le
    dsimp [g]; positivity
  have hval := integral_eq_lintegral_of_nonneg_ae hnn (show AEStronglyMeasurable g _ by dsimp [g]; fun_prop)
  rw [Measure.real,diskMeasure,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_lensCuts ..),
    harea,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← hval,← integral_const_mul,
    intervalIntegral.integral_of_le hle]
  apply setIntegral_congr_fun measurableSet_Ioc; intro r _; dsimp [g]; ring

/-- Derive the spherical two-cap integral for all ten simplex pairs, with the hemisphere
endpoint included, from only the orthonormal plane projection law. -/
theorem lensIntegralLaw_of_diskProjectionLaw {σ : Measure S3} (h : DiskProjectionLaw σ) : LensIntegralLaw σ := by
  intro i j hij t ht
  rw [capPair_real_eq_diskCuts h hij.ne]
  have hb := lens_beta_range
  exact diskMeasure_lensCuts hb.1 hb.2 (cos_nonneg_of_mem_Icc ⟨by linarith [hb.1,ht.1,pi_pos],ht.2⟩)
    (cos_le_cos_of_nonneg_of_le_pi hb.1.le (by linarith [ht.2,pi_pos]) ht.1.le)

#print axioms diskMeasure_lensCuts
#print axioms lensIntegralLaw_of_diskProjectionLaw
end
end CapBody
