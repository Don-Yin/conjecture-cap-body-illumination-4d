import CapBody.Radii
import Mathlib.Analysis.Real.Pi.Bounds

/-! Explicit regular unit simplex in four dimensions, with its closed covering radius. -/
namespace CapBody
open Real
open scoped InnerProductSpace
noncomputable section

def simplex : Fin 5 → E :=
  let k := √5 / 4
  ![!₂[1,0,0,0], !₂[-1/4,k,k,k], !₂[-1/4,k,-k,-k], !₂[-1/4,-k,k,-k], !₂[-1/4,-k,-k,k]]

private theorem inner_four (v z : E) : ⟪v,z⟫_ℝ = v 0*z 0 + v 1*z 1 + v 2*z 2 + v 3*z 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]; ring

local macro "eval_simplex" : tactic => `(tactic|
  (simp [inner_four, simplex, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq] <;>
   ring_nf <;> norm_num <;> ring))

theorem simplex_gram (i j : Fin 5) : ⟪simplex i,simplex j⟫_ℝ = if i = j then 1 else -1/4 := by
  fin_cases i <;> fin_cases j <;> eval_simplex

theorem simplex_unit (i : Fin 5) : ‖simplex i‖ = 1 := by
  have h := simplex_gram i i; rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (simplex i)]

private theorem simplex_frame (z : E) :
    (∑ i, ⟪simplex i,z⟫_ℝ) = 0 ∧ (∑ i, ⟪simplex i,z⟫_ℝ ^ 2) = (5/4)*‖z‖^2 := by
  constructor <;> eval_simplex

/-- The equality threshold is a closed cover, not an open one. -/
theorem simplex_cover {z : E} (hz : ‖z‖ = 1) : ∃ i, (1:ℝ)/4 ≤ ⟪simplex i,z⟫_ℝ := by
  let m (i : Fin 5) := ⟪simplex i,z⟫_ℝ
  obtain ⟨k,_,hmax⟩ := Finset.univ.exists_max_image m Finset.univ_nonempty
  have h (i : Fin 5) : m i ^ 2 ≤ (m k - 1) * m i + m k := by
    have hlo := neg_le_of_abs_le (abs_real_inner_le_norm (simplex i) z)
    rw [simplex_unit,hz,mul_one] at hlo
    change -1 ≤ m i at hlo
    nlinarith [mul_nonneg (sub_nonneg.mpr (hmax i (Finset.mem_univ _))) (show 0 ≤ 1 + m i by linarith)]
  obtain ⟨hs,hsq⟩ := simplex_frame z
  change (∑ i, m i) = 0 at hs
  change (∑ i, m i ^ 2) = _ at hsq
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, zero_add, hsq, hz] at hsum
  exact ⟨k, by change (1:ℝ)/4 ≤ m k; linarith⟩

/-- The only targets not strictly covered at the limiting height are the five antipodes. -/
theorem equality_sites {z : E} (hz : ‖z‖ = 1) :
    (∀ i, ⟪simplex i,z⟫_ℝ ≤ 1/4) ↔ ∃ i, z = -simplex i := by
  constructor
  · intro hi
    let m (i : Fin 5) := ⟪simplex i,z⟫_ℝ
    obtain ⟨hs,h2⟩ := simplex_frame z
    change (∑ i, m i) = 0 at hs; change (∑ i, m i^2) = _ at h2
    have nn (i) : 0 ≤ (1+m i)*(1/4-m i) := by
      have h := neg_le_of_abs_le (abs_real_inner_le_norm (simplex i) z)
      rw [simplex_unit,hz,mul_one] at h
      exact mul_nonneg (by change 0 ≤ 1 + ⟪simplex i,z⟫_ℝ; linarith) (sub_nonneg.mpr (hi i))
    have he : (∑ i, (1+m i)*(1/4-m i)) = 0 := by
      simp_rw [show ∀ i, (1+m i)*(1/4-m i) = 1/4-(3/4)*m i-m i^2 from fun i => by ring]
      simp [Finset.sum_sub_distrib,← Finset.mul_sum,hs,h2,hz]; norm_num
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ => nn i)).mp he
    have hmine : ∃ i, m i = -1 := by
      by_contra! hn
      have hall (i) : m i = 1/4 := by
        obtain h | h := mul_eq_zero.mp (hzero i (Finset.mem_univ _)) <;> grind
      simp [hall] at hs
    obtain ⟨i,hm⟩ := hmine
    have hsq := norm_add_sq_real (simplex i) z
    rw [simplex_unit,hz,show ⟪simplex i,z⟫_ℝ = -1 from hm] at hsq
    have hz' : ‖simplex i + z‖ = 0 := by nlinarith [norm_nonneg (simplex i + z)]
    exact ⟨i,eq_neg_of_add_eq_zero_right (norm_eq_zero.mp hz')⟩
  · rintro ⟨i,rfl⟩ j
    rw [inner_neg_right,simplex_gram]; split <;> norm_num

/-- Below the first grid endpoint the strict inequality holds for *every* orientation.
In particular the borderline `sin r = 1/4` is kept in the table instead of dropped. -/
theorem small_strict {p : E} (hp : 1 < ‖p‖) (hs : radius p ≤ 896 * π / 11520) :
    cos (π/2 - radius p) < (1:ℝ)/4 := by
  rw [cos_pi_div_two_sub]
  linarith [sin_le (radius_range hp).1.le, Real.pi_lt_d4]

#print axioms simplex_gram
#print axioms simplex_cover
#print axioms equality_sites
#print axioms small_strict
end
end CapBody
