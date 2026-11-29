import CapBody.TwoFrameScalar

/-! Boundary conventions of inequality (1) of docs/frame-mixture.md (optional supplement).

`scalar_budget_closed` already covers the closed range `0 ≤ r ≤ π/2` and the strict cutoff test.
Here the two hit thresholds are treated: at `sin r = 1/4` and `sin r = 1/2` the miss bound that
replaces `0` is positive, so the strict tests in `m5`/`m8` are the conservative choice and (1)
also holds if `0` is used at equality. -/
namespace CapBody.TwoFrames
open Real Set
noncomputable section

namespace Scalar

theorem delta_upper : arctan (2/5) ≤ 0.381 := by
  have hpi := Real.pi_gt_three
  have hc0 : 0 < cos (0.381 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcb := Real.cos_bound (x := 0.381) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.381)] at hcb
  have hcu := (abs_le.mp hcb).2
  have hs := Real.sin_ge_sub_cube (x := 0.381) (by norm_num)
  have ht : (2/5 : ℝ) ≤ tan 0.381 := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc0]; linarith
  calc arctan (2/5) ≤ arctan (tan 0.381) := Real.arctan_le_arctan_iff.mpr ht
    _ = 0.381 := Real.arctan_tan (by linarith) (by linarith)

theorem arctan_sixth_lower : (0.165 : ℝ) ≤ arctan (1/6) := by
  apply le_arctan_of_sin_le (by norm_num) (by norm_num)
  have h := Real.sin_bound (x := 0.165) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.165)] at h
  have h2 := (abs_le.mp h).2
  have hc := Real.one_sub_sq_div_two_le_cos (x := 0.165)
  linarith

/-- At the simplex hit threshold the clipped miss bound is positive. -/
theorem m5_pos_at_threshold {r : ℝ} (hr : r ∈ Icc 0 (π / 2)) (h : sin r = 1/4) : 0 < m5 r := by
  have hpi := Real.pi_gt_d6
  obtain ⟨hα1, hα2⟩ := alpha_bounds
  obtain ⟨hδ1, -⟩ := delta_bounds
  have hδ3 := delta_upper
  obtain ⟨hq1, hq2⟩ := sqrt15_bounds
  have hβ := beta_eq
  have hrα : r = arcsin (1/4) := by
    rw [← h, Real.arcsin_sin (by linarith [hr.1]) hr.2]
  have h5 := pi_m5_lens (r := r) (by linarith) (max_lt (by linarith) (by linarith))
  rw [max_eq_right (by linarith)] at h5
  obtain ⟨hd1, hd2⟩ := delta_trig
  simp only [G] at h5
  rw [hd1, hd2] at h5
  have hpos : 0 < π * m5 r := by rw [h5]; linarith
  exact (mul_pos_iff_of_pos_left Real.pi_pos).mp hpos

/-- At the axis hit threshold the clipped miss bound is positive. -/
theorem m8_pos_at_threshold {r : ℝ} (hr : r ∈ Icc 0 (π / 2)) (h : sin r = 1/2) : 0 < m8 r := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  obtain ⟨-, ha2⟩ := arctan_sixth_bounds
  have ha3 := arctan_sixth_lower
  have hy8 := arctan_seven_fifths
  have hr6 : r = π / 6 := by
    have h1 : r = arcsin (1/2) := by rw [← h, Real.arcsin_sin (by linarith [hr.1]) hr.2]
    rw [h1, ← Real.sin_pi_div_six, Real.arcsin_sin (by linarith) (by linarith)]
  have h8 := pi_m8_lens (r := r) (by linarith) (max_lt (by linarith) (by linarith))
  rw [max_eq_right (by linarith)] at h8
  obtain ⟨ht1, -⟩ := arctan_trig (7/5)
  have ht2 := Real.cos_sq_arctan (7/5)
  simp only [G] at h8
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm (cos (arctan (7/5))), ht1, ht2]
    at h8
  have hpos : 0 < π * m8 r := by rw [h8]; norm_num; linarith
  exact (mul_pos_iff_of_pos_left Real.pi_pos).mp hpos

end Scalar

open Scalar in
/-- Inequality (1) under any boundary convention: on the closed range of radii, with the `1/100`
term only strictly above the cutoff, and with `0` also allowed at the two hit thresholds. -/
theorem scalar_budget_any_convention {r a b : ℝ} (hr : r ∈ Icc 0 (π / 2))
    (ha : a = m5 r ∨ (sin r = 1/4 ∧ a = 0)) (hb : b = m8 r ∨ (sin r = 1/2 ∧ b = 0)) :
    (5 * a + b) / 6 ≤ (27/5) * area4 r + (if cutoff < r then 1/100 else 0) := by
  have h := scalar_budget_closed hr
  have ha' : a ≤ m5 r := by
    rcases ha with rfl | ⟨hs, rfl⟩
    · exact le_rfl
    · exact (m5_pos_at_threshold hr hs).le
  have hb' : b ≤ m8 r := by
    rcases hb with rfl | ⟨hs, rfl⟩
    · exact le_rfl
    · exact (m8_pos_at_threshold hr hs).le
  linarith

end
end CapBody.TwoFrames
