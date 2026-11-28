import CapBody.Surface
import CapBody.Bridge
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall

/-! Sample one uniform point q on the standard Euclidean 3-sphere. Right multiplication by q⁻¹
is a common orthogonal map for the five directions. The inverse orbit of a fixed a is q ↦ a*q,
an orthogonal change of coordinates. No joint independence or Haar-orbit hypothesis. -/
namespace CapBody
open Set MeasureTheory Quaternion
open scoped InnerProductSpace
noncomputable section

private abbrev Q := Metric.sphere (0:ℍ) 1
private abbrev coord := Quaternion.linearIsometryEquivTuple
private def quat (z : S3) : Q := ⟨coord.symm z,
  mem_sphere_zero_iff_norm.mpr ((coord.symm.norm_map z).trans (sphere_unit z))⟩

private def rightMul (q : Q) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := x*(q:ℍ)
  invFun x := x*(q:ℍ)⁻¹
  left_inv x := by dsimp; rw [mul_assoc,mul_inv_cancel₀ (ne_zero_of_mem_unit_sphere q),mul_one]
  right_inv x := by dsimp; rw [mul_assoc,inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere q),mul_one]
  map_add' x y := add_mul ..
  map_smul' r x := by simp
  norm_map' x := by simp [norm_mul]

private def leftMul (q : Q) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := (q:ℍ)*x
  invFun x := (q:ℍ)⁻¹*x
  left_inv x := by dsimp; rw [← mul_assoc,inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere q),one_mul]
  right_inv x := by dsimp; rw [← mul_assoc,mul_inv_cancel₀ (ne_zero_of_mem_unit_sphere q),one_mul]
  map_add' x y := mul_add ..
  map_smul' r x := by simp
  norm_map' x := by simp [norm_mul]

private def orientation (q : S3) : Rotation := (coord.symm.trans (rightMul (quat q)).symm).trans coord

theorem quaternion_orbit (z : S3) : MeasurePreserving (fun q => back (orientation q) z) uniformSphere uniformSphere :=
  uniform_back ((coord.symm.trans (leftMul (quat z))).trans coord).symm

/-- No assumption about existence, measurability or uniformity of random rotations remains. -/
theorem ten_of_uniform_regions {s : Finset E} (hp : ∀ p ∈ s, 1 < ‖p‖) (hc : Convex ℝ (body s))
    (budget : ∑ p ∈ s, uniformSphere.real (missedRegion (radius p)) ≤ 299/50) :
    ∃ v : Fin 10 → E, (∀ i, ‖v i‖ = 1) ∧ ∀ x ∈ frontier (body s), ∃ i, Illuminates (body s) x (v i) :=
  ten_of_regions uniformSphere uniformSphere orientation quaternion_orbit hp hc budget

/-- Specialize the general row-to-frontier theorem to the concrete quaternion frame. -/
theorem ten_of_uniform_rows (rows : SphericalRows uniformSphere) : TenDirectionTarget :=
  ten_of_spherical_rows uniformSphere uniformSphere orientation quaternion_orbit rows

#print axioms quaternion_orbit
#print axioms ten_of_uniform_regions
end
end CapBody
