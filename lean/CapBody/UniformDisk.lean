import CapBody.DiskRotations
import CapBody.UniformDiskSlices

/-! The first two real coordinates of the normalized spherical measure in dimension four
have precisely constant density on the unit disk. The cone definition of surface measure
accounts for the normalization; `UniformDiskSlices` computes the actual cone volumes. -/
namespace CapBody
open Set MeasureTheory Metric
open scoped ENNReal Pointwise
noncomputable section
namespace UniformDisk

private def pack (x : E) : ℂ × ℂ := (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)

private theorem pack_preserving : MeasurePreserving pack := by
  let e := @finSumFinEquiv 2 2
  have h₁ := volume_measurePreserving_piCongrLeft (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) e.symm
  have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)
  have h₃ := (Complex.volume_preserving_equiv_real_prod.symm _).comp (volume_preserving_finTwoArrow ℝ)
  exact ((h₃.prod h₃).comp (h₂.comp h₁)).comp (PiLp.volume_preserving_ofLp (Fin 4))

private theorem pack_energy (x : E) : energy (pack x) = ‖x‖ ^ 2 := by
  simp [energy, pack, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]; ring

private theorem pack_fst_smul (r : ℝ) (x : E) : (pack (r • x)).1 = r • (pack x).1 := by
  apply Complex.ext <;> simp [pack]

private def coord (z : S3) : ℂ := (pack z).1

private theorem coord_measurable : Measurable coord :=
  measurable_fst.comp (pack_preserving.measurable.comp measurable_subtype_coe)

private theorem cone_eq (s : Set ℂ) :
    Ioo (0:ℝ) 1 • ((↑) '' (coord ⁻¹' s) : Set E) = pack ⁻¹' conePatch s := by
  ext x
  change _ ↔ energy (pack x) ∈ Ioo 0 1 ∧ (Real.sqrt (energy (pack x)))⁻¹ • (pack x).1 ∈ s
  rw [pack_energy, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · rintro ⟨r,hr,_,⟨z,hz,rfl⟩,rfl⟩
    rw [norm_smul_of_nonneg hr.1.le, sphere_unit, mul_one, pack_fst_smul, inv_smul_smul₀ hr.1.ne']
    exact ⟨⟨sq_pos_of_pos hr.1, by nlinarith [sq_nonneg (1-r), mul_pos hr.1 (sub_pos.mpr hr.2)]⟩,hz⟩
  · rintro ⟨⟨hl,hu⟩,hm⟩
    have hn : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
    let z : S3 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by simp [norm_smul_of_nonneg,hn.le,hn.ne'])⟩
    refine ⟨‖x‖,⟨hn, by nlinarith [sq_nonneg (‖x‖-1)]⟩, _, ⟨z, ?_,rfl⟩,smul_inv_smul₀ hn.ne' x⟩
    change (pack (‖x‖⁻¹ • x)).1 ∈ s
    rwa [pack_fst_smul]

private theorem mass_coeff :
    (((volume : Measure E).toSphere univ)⁻¹ * (4 : ℝ≥0∞)) * ENNReal.ofReal (Real.pi / 2) =
      ENNReal.ofReal (1 / Real.pi) := by
  have hd : Module.finrank ℝ E = 4 := by simp
  have hb : volume (Metric.ball (0:E) 1) = ENNReal.ofReal (Real.pi^2/2) := by
    simpa using InnerProductSpace.volume_ball_of_dim_even (k := 2) hd (0:E) 1
  rw [Measure.toSphere_apply_univ,hd,hb]; norm_num only [Nat.cast_ofNat]
  have h : ENNReal.ofReal (Real.pi^2/2) ≠ 0 := by positivity
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.ofReal_ne_top).mp
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ Real.pi^2/2 by positivity),
    ENNReal.toReal_ofReal, Real.pi_pos.le, div_nonneg]
  field_simp

private theorem standard_complex_apply {s : Set ℂ} (hs : MeasurableSet s) :
    uniformSphere (coord ⁻¹' s) = ENNReal.ofReal (1 / Real.pi) * volume (s ∩ closedBall 0 1) := by
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul,
    Measure.toSphere_apply' _ (coord_measurable hs), cone_eq,
    pack_preserving.measure_preimage (measurableSet_conePatch hs).nullMeasurableSet,
    volume_conePatch hs, show Module.finrank ℝ E = 4 by simp, Nat.cast_ofNat,
    ← mul_assoc, ← mul_assoc, mass_coeff]

end UniformDisk
open UniformDisk

/-- Actual pushforward of `uniformSphere` by the first two coordinates, including its scale. -/
theorem standard_disk_projection :
    Measure.map (fun z : S3 ↦ ((z:E) 0, (z:E) 1)) uniformSphere = diskMeasure := by
  let c := Complex.measurableEquivRealProd
  let D := {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ 1}
  have hD : c ⁻¹' D = closedBall (0:ℂ) 1 := by
    ext x
    change x.re ^ 2 + x.im ^ 2 ≤ 1 ↔ _
    rw [mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg x) zero_le_one,
      Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]
  have hc : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  change Measure.map (c ∘ coord) uniformSphere = diskMeasure
  ext s hs
  rw [Measure.map_apply (c.measurable.comp coord_measurable) hs, diskMeasure, Measure.smul_apply,
    smul_eq_mul, Measure.restrict_apply hs]
  change uniformSphere (coord ⁻¹' (c ⁻¹' s)) = ENNReal.ofReal (1/Real.pi) * volume (s ∩ D)
  rw [standard_complex_apply (c.measurable hs), ← hD, ← preimage_inter,
    Complex.volume_preserving_equiv_real_prod.measure_preimage (hs.inter hc).nullMeasurableSet]

/-- Along every orthonormal pair the coordinates of a uniform sphere point are uniform on
    the planar disk. No projection or integration law is assumed. -/
theorem uniform_disk_projection : DiskProjectionLaw uniformSphere :=
  disk_projection_of_standard standard_disk_projection

#print axioms standard_disk_projection
#print axioms uniform_disk_projection
end
end CapBody
