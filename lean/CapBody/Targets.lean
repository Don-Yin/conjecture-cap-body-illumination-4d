import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull

/-! Geometry of the target. `Audit.lean` gives a theorem with explicit analytic hypotheses. -/
namespace CapBody

abbrev E := EuclideanSpace ℝ (Fin 4)

def ball : Set E := Metric.closedBall 0 1

/-- A convex union of the unit ball and finitely many spikes. -/
def IsCapBody (K : Set E) : Prop :=
  Convex ℝ K ∧ ∃ (n : ℕ) (p : Fin n → E), (∀ i, 1 < ‖p i‖) ∧
    K = ball ∪ ⋃ i, convexHull ℝ (insert (p i) ball)

/-- A ray starting at `x` enters the interior of the body in direction `v`. -/
def Illuminates (K : Set E) (x v : E) : Prop := ∃ t : ℝ, 0 < t ∧ x + t • v ∈ interior K

/-- Allow repeated unit directions, so a witness using fewer than ten also qualifies. -/
def TenDirectionTarget : Prop := ∀ K : Set E, IsCapBody K →
  ∃ v : Fin 10 → E, (∀ i, ‖v i‖ = 1) ∧ ∀ x ∈ frontier K, ∃ i, Illuminates K x (v i)

end CapBody
