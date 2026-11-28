import CapBody.Numbers
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace CapBody

/-- `x` is a nonnegative real histogram (true cap counts are integers). -/
noncomputable def total (rs : List Row) (x : Fin rs.length → ℝ) (k : Row → Nat) : ℝ :=
  ∑ i, x i / (scale : ℝ) * (k (rs.get i) : ℝ)

/-- Weak duality without trusting an optimizer or using any integrality assumption. -/
theorem dualTotal (rs : List Row) (u v d : Nat) (x : Fin rs.length → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : rs.all (columnOK u v d) = true) :
    (d : ℝ) * total rs x Row.miss ≤ u * total rs x Row.area + v * total rs x Row.gauge := by
  have one (i : Fin rs.length) : d * (rs.get i).miss ≤ u * (rs.get i).area + v * (rs.get i).gauge := by
    simpa [columnOK] using (List.all_eq_true.mp hc (rs.get i) (List.get_mem ..))
  unfold total
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : (d : ℝ) * (rs.get i).miss ≤ (u : ℝ) * (rs.get i).area + (v : ℝ) * (rs.get i).gauge := by
    exact_mod_cast one i
  have hx' : 0 ≤ x i / (scale : ℝ) := div_nonneg (hx i) (Nat.cast_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left h hx']

set_option maxRecDepth 8192 in
/-- All 50 coefficients from the paper's grid; the active bin has no large-cap cost. -/
theorem paperDual (x : Fin paperRows.length → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ha : total paperRows x Row.area ≤ 1) :
    total paperRows x Row.miss ≤ 11194214 / 1654995 := by
  have h := dualTotal paperRows 11194214 0 1654995 x hx (by decide)
  norm_num at h
  linarith

set_option maxRecDepth 8192 in
/-- The certified test on the 73 intervals is kernel reduction, not `native_decide`. -/
theorem packingDual (x : Fin gaugeRows.length → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ha : total gaugeRows x Row.area ≤ 1) (hg : total gaugeRows x Row.gauge ≤ 1) :
    total gaugeRows x Row.miss ≤ 299 / 50 := by
  have h := dualTotal gaugeRows 240 59 50 x hx (by decide)
  norm_num at h
  linarith

set_option maxRecDepth 8192 in
theorem meshCoverage : tiles 50 0 paperRows = true ∧ tiles 5760 896 gaugeRows = true := by decide

theorem fiveMore (n : ℕ) (h : (n : ℝ) ≤ 299 / 50) : 5 + n ≤ 10 := by
  have h' : (n : ℝ) < 6 := by linarith
  have h'' : n < 6 := by exact_mod_cast h'
  omega

#print axioms paperDual
#print axioms packingDual
#print axioms meshCoverage
#print axioms fiveMore
end CapBody
