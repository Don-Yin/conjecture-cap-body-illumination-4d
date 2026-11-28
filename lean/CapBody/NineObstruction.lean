import CapBody.SphereAnalysis

/-! Why the two continuous scalar budgets cannot certify nine, even with a different
initial template. Ten equal radii pass the budgets, but ten such centers do not exist. -/
namespace CapBody
open Real Set
open scoped InnerProductSpace
noncomputable section

private theorem quarter_area_lt : 10 * area4 (π/4) < 1 := by
  rw [area4,sin_pi_div_four,cos_pi_div_four]; field_simp
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),pi_lt_d4]

private theorem quarter_weight_lt : 10 * weight4 (π/4) < 1 := by
  let b := height (π/4); let y := arccos b
  have hcut : arctan (2/3:ℝ) ≤ π/4 := by rw [← arctan_one]; exact arctan_le_arctan_iff.mpr (by norm_num)
  have hb : b = (√2/2)/√5 := by
    unfold b height; rw [cos_pi_div_four,sin_pi_div_four,show 3*(√2/2)-2*(√2/2)=√2/2 by ring,max_eq_right (by positivity)]
  have hb₀ : 0 ≤ b := le_max_left ..
  have hb₂ : b^2 = 1/10 := by rw [hb,div_pow,div_pow,sq_sqrt (by norm_num),sq_sqrt (by norm_num)]; norm_num
  have hb₁ : b ≤ 1 := by nlinarith [hb₂]
  have hy : y ∈ Icc 0 (π/2) := ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr hb₀⟩
  have hcos : cos y = b := cos_arccos (by linarith) hb₁
  have sc : sin y*cos y = 3/10 := by
    have h : (sin y*cos y)^2 = 9/100 := by rw [mul_pow,sin_sq,hcos,hb₂]; norm_num
    have h' := mul_nonneg (sin_nonneg_of_mem_Icc (show y ∈ Icc 0 π from ⟨hy.1,by linarith [hy.2,pi_pos]⟩)) (hcos ▸ hb₀)
    nlinarith only [h,h',sq_nonneg (sin y*cos y-3/10)]
  have h4 : sin (4*y) = 4*(sin y*cos y)*(2*(cos y)^2-1) := by
    rw [show 4*y = 2*(2*y) by ring,sin_two_mul,sin_two_mul,cos_two_mul]; ring
  have hle : y ≤ π/2-3/10 := by
    apply (strictAntiOn_cos.le_iff_ge (show π/2-3/10 ∈ Icc 0 π from ⟨by linarith [pi_gt_three],by linarith [pi_pos]⟩)
      (show y ∈ Icc 0 π from ⟨hy.1,by linarith [hy.2,pi_pos]⟩)).mp
    rw [cos_pi_div_two_sub,hcos]; exact (sin_le (by norm_num : 0 ≤ (3:ℝ)/10)).trans (by nlinarith only [hb₂,hb₀])
  rw [weight4,if_pos hcut]
  change 10*(((y-sin (4*y)/4)/(4*π)-b^2*area4 y)/(1-b^2)) < 1
  rw [area4,h4,sc,hcos,hb₂]; field_simp; linarith only [hle,pi_gt_three]

/-- `k` uniformly rotated initial directions miss each 45° cap with probability at least
`1 - k*A(π/4)` by the union bound. Even the two exact, unbinned costs admit this formal list. -/
theorem two_budget_nine_obstruction :
    10*area4 (π/4) < 1 ∧ 10*weight4 (π/4) < 1 ∧
    ∀ k : ℝ, 0 < k → 10 < k + 10*(1-k*area4 (π/4)) := by
  refine ⟨quarter_area_lt,quarter_weight_lt,fun k hk => ?_⟩
  nlinarith only [mul_pos hk (sub_pos.mpr quarter_area_lt)]

/-- Equal 45° base caps actually have mutually nonpositive center products. Evaluate the
packing inequality along both signs of the four basis vectors: their cardinality is at most 8. -/
theorem obtuse_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → E)
    (hx : ∀ i ∈ s, ‖x i‖ = 1) (hxy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i,x j⟫_ℝ ≤ 0) : s.card ≤ 8 := by
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  have proj (j : Fin 4) : (∑ i ∈ s, ⟪x i,B j⟫_ℝ^2) ≤ 2 := by
    have hz (z : E) (hu : ‖z‖=1) := sumScores s x z (fun _ => 0) hu hx (fun _ _ => le_rfl)
      (fun _ _ => by norm_num) (by simpa using hxy)
    have hp := hz (B j) (B.orthonormal.norm_eq_one _); have hn := hz (-B j) (by simp [B.orthonormal.norm_eq_one])
    have hs (m : ℝ) : score 0 m + score 0 (-m) = m^2 := by
      rcases lt_trichotomy m 0 with h | rfl | h
      · simp [score,h,h.not_gt]
      · simp [score]
      · simp [score,h,h.not_gt]
    simp only [inner_neg_right] at hn
    have H := add_le_add hp hn; rw [← Finset.sum_add_distrib] at H; norm_num only [hs,Nat.reduceAdd,one_add_one_eq_two] at H; exact H
  have hh (i : ι) (hi : i ∈ s) : (∑ j, ⟪x i,B j⟫_ℝ^2) = 1 := by
    have H := B.sum_sq_norm_inner_left (x i); simpa [Real.norm_eq_abs,hx i hi] using H
  have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ => proj j)
  rw [Finset.sum_comm,Finset.sum_congr rfl hh] at H
  norm_num at H; exact_mod_cast H

#print axioms two_budget_nine_obstruction
#print axioms obtuse_bound
end
end CapBody
