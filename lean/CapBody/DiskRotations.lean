import CapBody.DiskProjection
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Two hyperplane reflections send one orthonormal pair to another, including when a pair
of axes already agrees. Thus only the pushforward of the first two coordinates needs computing. -/
namespace CapBody
open MeasureTheory Submodule
open scoped InnerProductSpace
noncomputable section

theorem align_pair {a b v w : E} (ha : ‖a‖ = ‖v‖) (hb : ‖b‖ = ‖w‖)
    (hab : ⟪a,b⟫_ℝ = 0) (hvw : ⟪v,w⟫_ℝ = 0) : ∃ R : Rotation, R a = v ∧ R b = w := by
  let A : Rotation := (ℝ ∙ (a-v))ᗮ.reflection
  let B : Rotation := (ℝ ∙ (A b-w))ᗮ.reflection
  have hA : A a = v := reflection_sub ha
  have hB : B (A b) = w := reflection_sub ((A.norm_map b).trans hb)
  have ho : ⟪v,A b⟫_ℝ = 0 := by rw [← hA,A.inner_map_map,hab]
  have hfix : B v = v := reflection_mem_subspace_eq_self <|
    mem_orthogonal_singleton_iff_inner_left.mpr (by rw [inner_sub_right,ho,hvw,sub_zero])
  exact ⟨A.trans B,by change B (A a) = v; rw [hA,hfix],hB⟩

/-- By orthogonal invariance, the fixed coordinate-plane calculation proves every instance. -/
theorem disk_projection_of_standard
    (h : Measure.map (fun z : S3 => ((z : E) 0, (z : E) 1)) uniformSphere = diskMeasure) :
    DiskProjectionLaw uniformSphere := by
  intro v w hv hw ho
  let e (i : Fin 4) : E := EuclideanSpace.single i 1
  have en (i : Fin 4) : ‖e i‖ = 1 := by simp [e]
  obtain ⟨R,hv',hw'⟩ := align_pair ((en 0).trans hv.symm) ((en 1).trans hw.symm)
    (by norm_num [e,EuclideanSpace.inner_single_left]) ho
  let f (z : S3) : ℝ × ℝ := ((z : E) 0, (z : E) 1)
  have eq : planeCoords v w = f ∘ back R := by
    funext z
    have entry (i : Fin 4) : ⟪R (e i),(z:E)⟫_ℝ = (R.symm (z:E)) i := by
      rw [← R.apply_symm_apply (z:E),R.inner_map_map,R.symm_apply_apply]; simp [e,EuclideanSpace.inner_single_left]
    exact Prod.ext (hv' ▸ entry 0) (hw' ▸ entry 1)
  have hf : Measurable f := by dsimp [f]; fun_prop
  rw [eq,← Measure.map_map hf (uniform_back R).measurable,(uniform_back R).map_eq]; exact h

#print axioms disk_projection_of_standard
end
end CapBody
