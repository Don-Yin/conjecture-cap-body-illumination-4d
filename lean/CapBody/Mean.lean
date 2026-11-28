import CapBody.Packing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The pointwise packing bound survives averaging, and its scalar angular integral is explicit.
The S³ angular marginal itself is the standard polar-coordinate formula, not assumed as a Lean axiom. -/
namespace CapBody
open MeasureTheory Real
open scoped InnerProductSpace

/-- The mean-score capacity bound for any probability distribution on unit vectors. -/
theorem meanPacking {ι E Ω : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι)
    (x : ι → E) (Z : Ω → E) (b : ι → ℝ) (hz : ∀ z, ‖Z z‖ = 1)
    (hx : ∀ i ∈ s, ‖x i‖ = 1) (hb₀ : ∀ i ∈ s, 0 ≤ b i) (hb : ∀ i ∈ s, b i^2 < 1)
    (hxy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≤ b i * b j)
    (hint : ∀ i ∈ s, Integrable (fun z => score (b i) ⟪x i, Z z⟫_ℝ) μ) :
    (∑ i ∈ s, ∫ z, score (b i) ⟪x i, Z z⟫_ℝ ∂μ) ≤ 1 := by
  rw [← integral_finsetSum _ hint]
  calc
    _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono (integrable_finsetSum _ hint) (integrable_const _) fun z =>
      sumScores s x (Z z) b (hz z) hx hb₀ hb hxy
    _ = 1 := by simp

/-- Integral of the score against the S³ angular density (take `y = arccos h`). -/
theorem angularMean (h y : ℝ) :
    (∫ t in 0..y, ((2 / π) / (1 - h^2)) * (sin t^2 * cos t^2 - h^2 * sin t^2)) =
      ((y - sin (4*y)/4)/(4*π) - h^2 * ((y - sin y * cos y)/π)) / (1-h^2) := by
  have h₁ : Continuous (fun t : ℝ => sin t ^ 2 * cos t ^ 2) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => h^2 * sin t ^ 2) := by fun_prop
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_sin_sq_mul_cos_sq, integral_sin_sq]
  simp only [mul_zero, sin_zero, cos_zero, zero_mul, sub_zero]
  ring

#print axioms meanPacking
#print axioms angularMean
end CapBody
