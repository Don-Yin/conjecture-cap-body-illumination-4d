import CapBody.AreaCertificate
import CapBody.LensIntegral
import CapBody.RandomFrame
import CapBody.WeightCertificate

/-! The 73 rows are theorems. The final result still takes the polar and lens integration
laws as explicit hypotheses; an axiom audit alone does not establish either law. -/
namespace CapBody
open Set Real
open scoped InnerProductSpace
noncomputable section

/-- Three directed bounds per row of the published table, proved by `all_coefficients`. -/
def CoefficientBounds : Prop := ∀ row ∈ gaugeRows,
    upper4 (tick row.hi) ≤ scaled row.miss ∧ scaled row.area ≤ area4 (tick row.lo) ∧
      scaled row.gauge ≤ weight4 (tick row.lo)

/-- The two columns taken as hypotheses by the v1.0.0 interface. -/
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

/-- The earlier interface that takes 146 directed comparisons as an explicit argument. -/
theorem ten_from_miss_weight (polar : PolarLaw uniformSphere) (lens : LensIntegralLaw uniformSphere)
    (coeff : MissWeightBounds) : TenDirectionTarget :=
  ten_from_analytic_inputs polar lens (coefficientBounds_iff_missWeightBounds.mpr coeff)

/-- The kernel checks all 219 directed comparisons without external numerical assumptions. -/
theorem all_coefficients : CoefficientBounds := fun r hr =>
  ⟨Cert.miss_column r hr, Cert.area_column r hr, Cert.weight_column r hr⟩

/-- Ten illumination directions from the two spherical laws alone. -/
theorem ten_from_spherical_laws (polar : PolarLaw uniformSphere) (lens : LensIntegralLaw uniformSphere) :
    TenDirectionTarget := ten_from_analytic_inputs polar lens all_coefficients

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
#print axioms Cert.miss_column
#print axioms Cert.area_column
#print axioms Cert.weight_column
#print axioms all_coefficients
#print axioms ten_from_spherical_laws
end
end CapBody
