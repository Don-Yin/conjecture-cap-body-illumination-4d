import CapBody.Audit
import CapBody.UniformDisk
import CapBody.PolarFromDisk
import CapBody.LensFromDisk

/-! Ten directions suffice for every convex union of a four-dimensional ball and finitely
many spikes. Both spherical integration laws used by the table argument are theorems here. -/
namespace CapBody

theorem uniform_polar_law : PolarLaw uniformSphere := polar_of_disk uniform_disk_projection

theorem uniform_lens_integral_law : LensIntegralLaw uniformSphere :=
  lensIntegralLaw_of_diskProjectionLaw uniform_disk_projection

/-- The finite-tip, non-symmetric target from Targets.lean, with no analytic or table hypotheses. -/
theorem ten_directions : TenDirectionTarget :=
  ten_from_spherical_laws uniform_polar_law uniform_lens_integral_law

#print axioms uniform_polar_law
#print axioms uniform_lens_integral_law
#print axioms ten_directions
end CapBody
