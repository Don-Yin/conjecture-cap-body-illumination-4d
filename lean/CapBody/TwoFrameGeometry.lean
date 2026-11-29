import CapBody.TwoFrameGeometry.Patch
import CapBody.LargeCapBudget
import CapBody.UniformDisk
import CapBody.PolarFromDisk
import CapBody.RandomFrame

/-! The geometric half of the frame-mixture proof (docs/frame-mixture.md): from the scalar
inequality (1) for all radii and the bound of nine on large caps, ten directions illuminate
every convex union of the four-dimensional unit ball and finitely many spikes.

Nothing here uses the 73-row table, its certificates, the simplex-only budget `299/50`, or
any earlier statement concluding nine or ten directions. The inputs taken from the existing
package are the normalized presentation with disjoint open normal cones, the strict apex
criterion, the planar projection of the uniform sphere measure, its two consequences (cap
area and planar cut area), and the quaternion orbit law. The sum of the right-hand sides of
(1) over the actual tips, at most `27/5 + 9/100`, is `mixture_budget` of
`CapBody/LargeCapBudget.lean`, reused unchanged; `large_cap_law` of `CapBody/LargeCap.lean`
then removes the large-cap hypothesis. -/
namespace CapBody.TwoFrames
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- The expected total number of directions of the frame mixture is at most
`(5/6)·5 + (1/6)·8 + 549/100 = 1099/100`: each tip's two miss probabilities are at most `m5`
and `m8` at its radius, and `mixture_budget` sums these bounds over the actual tips. -/
theorem mixture_total (scalar : ScalarBudget) (large : LargeCapLaw) (σ : Measure S3)
    [IsProbabilityMeasure σ] (polar : PolarLaw σ) (disk : DiskProjectionLaw σ) {s : Finset E}
    (hp : ∀ p ∈ s, 1 < ‖p‖) (hd : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (visible p) (visible q)) :
    (5/6 : ℝ) * (5 + ∑ p ∈ s, σ.real (frameMissed simplex (radius p))) +
      (1/6) * (8 + ∑ p ∈ s, σ.real (frameMissed axes (radius p))) ≤ 1099/100 := by
  have per (p) (h : p ∈ s) : (5 * σ.real (frameMissed simplex (radius p)) +
      σ.real (frameMissed axes (radius p))) / 6 ≤ (5 * m5 (radius p) + m8 (radius p)) / 6 := by
    have hr := radius_range (hp p h)
    have hr' : radius p ∈ Icc 0 (π/2) := ⟨hr.1.le,hr.2.le⟩
    linarith [simplex_miss_le σ polar disk hr',axes_miss_le σ polar disk hr']
  have hsum := (Finset.sum_le_sum per).trans (mixture_budget σ polar scalar large hp hd)
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  linarith

/-- Ten directions from the scalar budget and the large-cap law alone: the two frames' miss
bounds, the averaging over frame and orientation, and the patching of missed tips are proved
here for the concrete uniform measure on the sphere and the quaternion orientation. -/
theorem ten_of_two_frame_bounds : ScalarBudget → LargeCapLaw → TenDirectionTarget := by
  intro scalar large K hK
  obtain ⟨s,hp,eq,hd⟩ := normalized_presentation hK
  have hc : Convex ℝ (body s) := eq ▸ hK.1
  rw [eq]
  have disk : DiskProjectionLaw uniformSphere := uniform_disk_projection
  have total := mixture_total scalar large uniformSphere (polar_of_disk disk) disk hp hd
  exact ten_of_frame_mixture uniformSphere uniformSphere _ quaternion_orbit hp hc
    (lt_of_le_of_lt total (by norm_num))

/-- Composition with the packing bound `large_cap_law`: only the scalar inequality remains. -/
theorem ten_of_scalar_budget : ScalarBudget → TenDirectionTarget :=
  fun scalar => ten_of_two_frame_bounds scalar large_cap_law

#print axioms mixture_total
#print axioms ten_of_two_frame_bounds
#print axioms ten_of_scalar_budget
end
end CapBody.TwoFrames
