import CapBody.AreaCertificate
import CapBody.LensIntegral
import CapBody.RandomFrame

/-! The final theorem advertises all its remaining hypotheses. No cap-body or random-frame
hypothesis is hidden in the numerical data: they concern only 73 fixed triples of real numbers. -/
namespace CapBody
open Set Real
open scoped InnerProductSpace
noncomputable section

/-- Original interface: three directed bounds per row. `area_column` now proves the middle
one independently of Arb. At the last endpoint `upper4 (π/2) = 1`. -/
def CoefficientBounds : Prop := ∀ row ∈ gaugeRows,
    upper4 (tick row.hi) ≤ scaled row.miss ∧ scaled row.area ≤ area4 (tick row.lo) ∧
      scaled row.gauge ≤ weight4 (tick row.lo)

/-- Only the two columns not yet bounded in Lean: miss probability above, packing cost below. -/
def MissWeightBounds : Prop := ∀ row ∈ gaugeRows,
  upper4 (tick row.hi) ≤ scaled row.miss ∧ scaled row.gauge ≤ weight4 (tick row.lo)

theorem coefficientBounds_iff_missWeightBounds : CoefficientBounds ↔ MissWeightBounds :=
  ⟨fun h r hr => ⟨(h r hr).1, (h r hr).2.2⟩,
   fun h r hr => ⟨(h r hr).1, area_column r hr, (h r hr).2⟩⟩

theorem ten_from_analytic_inputs (polar : PolarLaw uniformSphere) (lens : LensIntegralLaw uniformSphere)
    (coeff : CoefficientBounds) : TenDirectionTarget := by
  have rows : SphericalRows uniformSphere := by
    refine ⟨fun r h => (miss_upper _ polar (lens_of_integral lens) (row_range h).2).trans (coeff _ h).1,
      fun r h v hv => ?_,fun r h v hv => ?_⟩
    · rw [closed_area _ polar hv ⟨(row_range h).1.1,by linarith [(row_range h).1.2,pi_pos]⟩]
      exact (coeff _ h).2.1
    · rw [mean_weight _ polar hv (row_range h).1.2]; exact (coeff _ h).2.2
  exact ten_of_uniform_rows rows

/-- Same frontier target with only 146 directed comparisons left as an explicit numerical input. -/
theorem ten_from_miss_weight (polar : PolarLaw uniformSphere) (lens : LensIntegralLaw uniformSphere)
    (coeff : MissWeightBounds) : TenDirectionTarget :=
  ten_from_analytic_inputs polar lens (coefficientBounds_iff_missWeightBounds.mpr coeff)

/-- A diagnostic counterexample to blindly using all distinct generators as vertices.
The smaller spike is redundant and the two open normal cones overlap. -/
theorem redundant_pair {e : E} (hu : ‖e‖ = 1) :
    spike ((2:ℝ) • e) ∪ spike ((3:ℝ) • e) = spike ((3:ℝ) • e) ∧
      (visible ((2:ℝ) • e) ∩ visible ((3:ℝ) • e)).Nonempty := by
  have hp : (2:ℝ) • e ∈ spike ((3:ℝ) • e) := mem_spike.mpr
    ⟨0,mem_ball.mpr (by simp),2/3,1/3,by norm_num,by norm_num,by norm_num,by module⟩
  refine ⟨union_eq_right.mpr (convexHull_min (insert_subset hp (ball_subset_spike _)) (convex_convexHull ..)),
    e,?_,?_⟩ <;> change ‖e‖ < _ <;> rw [real_inner_smul_right, real_inner_self_eq_norm_sq,hu] <;> norm_num

#print axioms redundant_pair
#print axioms ten_from_analytic_inputs
#print axioms ten_from_miss_weight
end
end CapBody
