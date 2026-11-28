import CapBody.Normalization

/-! From disjoint visible cones to the exact cosine separation needed by the packing row. -/
namespace CapBody
open Set Real
open scoped InnerProductSpace
noncomputable section

def center (p : E) : E := ‖p‖⁻¹ • p
def radius (p : E) : ℝ := arccos ‖p‖⁻¹

theorem center_unit {p : E} (hp : 1 < ‖p‖) : ‖center p‖ = 1 := by
  simpa [center] using (radial_patch hp).1

theorem radius_range {p : E} (hp : 1 < ‖p‖) : 0 < radius p ∧ radius p < π/2 := by
  have hn : 0 < ‖p‖ := by linarith
  exact ⟨arccos_pos.mpr (inv_lt_one_of_one_lt₀ hp), arccos_lt_pi_div_two.mpr (inv_pos.mpr hn)⟩

theorem cos_radius {p : E} (hp : 1 < ‖p‖) : cos (radius p) = ‖p‖⁻¹ :=
  cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (inv_nonneg.mpr (norm_nonneg p))) (inv_lt_one_of_one_lt₀ hp).le

private theorem sin_radius {p : E} (hp : 1 < ‖p‖) : sin (radius p) = √(‖p‖^2-1)/‖p‖ := by
  have hn : 0 < ‖p‖ := by linarith
  have hsq : 0 ≤ ‖p‖^2-1 := by nlinarith
  rw [eq_div_iff hn.ne']
  have h : (sin (radius p) * ‖p‖)^2 = ‖p‖^2 - 1 := by
    rw [mul_pow, sin_sq, cos_radius hp]; field_simp
  have hs : 0 ≤ sin (radius p) := sin_nonneg_of_mem_Icc ⟨(radius_range hp).1.le, by linarith [(radius_range hp).2,pi_pos]⟩
  nlinarith [Real.sqrt_nonneg (‖p‖^2-1), Real.sq_sqrt hsq, mul_nonneg hs hn.le]

/-- A point of the apex segment in the ball gives the mixed-radius distance inequality,
including equality at tangency. No strict disjointness of the closed base caps is used. -/
theorem center_separation {p q : E} (hp : 1 < ‖p‖) (hq : 1 < ‖q‖) (hd : Disjoint (visible p) (visible q)) :
    ⟪center p, center q⟫_ℝ ≤ cos (radius p + radius q) := by
  obtain ⟨_,⟨a,b,ha,hb,hab,rfl⟩,hx⟩ := segment_meets_ball hd
  have hx' := mem_ball.mp hx
  have ha' : 0 < a := by
    rcases ha.eq_or_lt with h | h
    · simp [← h, show b = 1 by linarith] at hx'; linarith
    · exact h
  have hb' : 0 < b := by
    rcases hb.eq_or_lt with h | h
    · simp [← h, show a = 1 by linarith] at hx'; linarith
    · exact h
  have hquad := sq_le_sq₀ (norm_nonneg (a • p + b • q)) (by norm_num : (0:ℝ) ≤ 1) |>.mpr hx'
  rw [norm_add_sq_real, norm_smul_of_nonneg ha, norm_smul_of_nonneg hb, real_inner_smul_left,
    real_inner_smul_right] at hquad
  have h₁ : 0 ≤ ‖p‖^2 - 1 := by nlinarith
  have h₂ : 0 ≤ ‖q‖^2 - 1 := by nlinarith
  have ham : 0 ≤ (a * √(‖p‖^2-1) - b * √(‖q‖^2-1))^2 := sq_nonneg _
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt h₁,Real.sq_sqrt h₂] at ham
  have hstrong : 2 * (a*b) * ⟪p,q⟫_ℝ ≤ 2 * (a*b) * (1 - √(‖p‖^2-1)*√(‖q‖^2-1)) := by
    nlinarith only [hquad, ham, congrArg (·^2) hab]
  have h := (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(a*b))).mp hstrong
  rw [center, center, real_inner_smul_left, real_inner_smul_right, cos_add, cos_radius hp,
    cos_radius hq, sin_radius hp, sin_radius hq]
  have hp' : 0 < ‖p‖ := by linarith
  have hq' : 0 < ‖q‖ := by linarith
  field_simp; linarith

/-- A smaller **closed** cap is inside the original **open** base cap, for unit directions.
This avoids using null boundaries for the area budget. -/
theorem visible_of_closed {p z : E} {l : ℝ} (hp : 1 < ‖p‖) (hz : ‖z‖ = 1)
    (hl : 0 ≤ l) (hr : l < radius p) (h : cos l ≤ ⟪center p,z⟫_ℝ) : z ∈ visible p := by
  have hn : 0 < ‖p‖ := by linarith
  have hlt : cos (radius p) < cos l := cos_lt_cos_of_nonneg_of_le_pi hl (by linarith [(radius_range hp).2,pi_pos]) hr
  rw [cos_radius hp] at hlt
  rw [center,real_inner_smul_left,← real_inner_comm p z] at h
  change ‖z‖ < ⟪z,p⟫_ℝ
  rw [hz]
  apply (mul_lt_mul_iff_right₀ (inv_pos.mpr hn)).mp
  simpa using hlt.trans_le h

#print axioms center_separation
#print axioms visible_of_closed
end
end CapBody
