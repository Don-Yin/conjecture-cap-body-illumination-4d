import CapBody.RandomReduction
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Normalize Mathlib's surface measure, defined by the volume of radial cones in ℝ⁴. -/
namespace CapBody
open Set MeasureTheory
open scoped Pointwise
noncomputable section

private abbrev surface := (volume : Measure E).toSphere

def uniformSphere : Measure S3 := (surface univ)⁻¹ • surface

instance : IsProbabilityMeasure uniformSphere := by
  constructor; change ((surface univ)⁻¹ • surface) univ = 1
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (fun h => (Measure.toSphere_ne_zero _) (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top surface univ)

private def sphereMap (R : Rotation) (x : S3) : S3 := ⟨R x,mem_sphere_zero_iff_norm.mpr ((R.norm_map _).trans (sphere_unit x))⟩

/-- Every orthogonal change of coordinates preserves this concrete spherical probability. -/
theorem uniform_back (R : Rotation) : MeasurePreserving (back R) uniformSphere uniformSphere := by
  let f := sphereMap R.symm
  have hf : Measurable f := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  have hcone (s : Set S3) : Ioo (0:ℝ) 1 • ((↑) '' (f ⁻¹' s) : Set E) =
      R.symm ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' s : Set E)) := by
    ext x; constructor
    · rintro ⟨a,ha,_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨a,ha,R.symm w,⟨f w,hw,rfl⟩,(R.symm.map_smul a w).symm⟩
    · rintro ⟨a,ha,_,⟨w,hw,rfl⟩,eq⟩
      have hm : sphereMap R w ∈ f ⁻¹' s := by
        change sphereMap R.symm (sphereMap R w) ∈ s
        have he : sphereMap R.symm (sphereMap R w) = w := Subtype.ext (R.symm_apply_apply w)
        rwa [he]
      refine ⟨a,ha,R w,⟨sphereMap R w,hm,rfl⟩,?_⟩
      simpa using congrArg R eq
  have raw : Measure.map f surface = surface := by
    ext s hs
    rw [Measure.map_apply hf hs,Measure.toSphere_apply' _ (hf hs),Measure.toSphere_apply' _ hs,hcone,
      R.symm.measurePreserving.measure_preimage_emb R.symm.toMeasurableEquiv.measurableEmbedding]
  change MeasurePreserving f _ _
  refine ⟨hf,?_⟩; unfold uniformSphere; rw [Measure.map_smul,raw]

#print axioms uniform_back
end
end CapBody
