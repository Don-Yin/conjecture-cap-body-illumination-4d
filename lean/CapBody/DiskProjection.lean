import CapBody.Surface

/-! A shared interface for factoring the two spherical integration laws through a planar measure.
The coordinates live in the product of two real lines; use the Euclidean disk, not the product norm ball. -/
namespace CapBody
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- Probability density `1/π` on the Euclidean unit disk, zero outside. -/
def diskMeasure : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / Real.pi) • volume.restrict {p : ℝ × ℝ | p.1^2 + p.2^2 ≤ 1}

/-- Orthogonal coordinates of a sphere point along two specified axes. -/
def planeCoords (v w : E) (z : S3) : ℝ × ℝ := (⟪v, (z : E)⟫_ℝ, ⟪w, (z : E)⟫_ℝ)

/-- A proposed common intermediate theorem; the definition does not postulate that it holds. -/
def DiskProjectionLaw (σ : Measure S3) : Prop := ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 →
  ⟪v, w⟫_ℝ = 0 → Measure.map (planeCoords v w) σ = diskMeasure

end
end CapBody
