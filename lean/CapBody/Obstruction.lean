import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace CapBody

/-- Eleven equal formal radii (NOT eleven packed caps) defeat both the area and rank-only test. -/
theorem quarter_obstruction :
    let a : ℝ := 1/4 - 1/(2 * Real.pi)
    11 * a < 1 ∧ 6 < 11 * (1 - 5 * a) ∧ Real.pi/4 + Real.pi/4 ≤ Real.pi/2 := by
  dsimp
  have hp := Real.pi_pos
  have h : 7 * Real.pi < 22 := by linarith [Real.pi_lt_d4]
  constructor
  · field_simp
    linarith
  constructor
  · field_simp
    linarith
  · linarith

#print axioms quarter_obstruction
end CapBody
