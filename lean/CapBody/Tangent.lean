import CapBody.Normalization

/-! At an actual, retained apex the strict ball hit is necessary as well as sufficient.
A ray tangent to the ball cannot enter elsewhere through a second spike. -/
namespace CapBody
open Set Real
open scoped InnerProductSpace
noncomputable section

private theorem weak_visible {p u : E} (hp : 1 < ‖p‖) (hu : ‖u‖ ≤ ⟪u,p⟫_ℝ) : u ∈ closure (visible p) := by
  apply Metric.mem_closure_iff.mpr; intro ε hε
  let t := ε/(2*‖p‖); have hn : 0 < ‖p‖ := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hlen : t*‖p‖ = ε/2 := by dsimp [t]; field_simp
  refine ⟨u+t • p,?_,?_⟩
  · change ‖u+t • p‖ < ⟪u+t • p,p⟫_ℝ
    apply (norm_add_le u (t • p)).trans_lt
    rw [norm_smul_of_nonneg ht.le,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    nlinarith only [hu,mul_pos ht (mul_pos hn (sub_pos.mpr hp))]
  · rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg ht.le,hlen]; linarith

private theorem support_weak_visible {s : Finset E} {p u : E} (hp : 1 < ‖p‖)
    (hd : ∀ q ∈ s, p ≠ q → Disjoint (visible p) (visible q)) (hu : ‖u‖ ≤ ⟪u,p⟫_ℝ) :
    ∀ y ∈ body s, ⟪u,y⟫_ℝ ≤ ⟪u,p⟫_ℝ := by
  have hb (x : E) (hx : x ∈ ball) : ⟪u,x⟫_ℝ ≤ ⟪u,p⟫_ℝ := by
    have H : ‖u‖*‖x‖ ≤ ‖u‖ := by simpa using mul_le_mul_of_nonneg_left (mem_ball.mp hx) (norm_nonneg u)
    exact (real_inner_le_norm ..).trans (H.trans hu)
  intro y hy; rcases mem_body.mp hy with h | ⟨q,hq,h⟩
  · exact hb _ h
  have he : ⟪u,q⟫_ℝ ≤ ⟪u,p⟫_ℝ := by
    by_cases hn : p=q
    · simp [hn]
    have ho : IsOpen (visible q) := isOpen_lt (by fun_prop) (by fun_prop)
    have dis := (hd q hq hn).closure_left ho
    by_contra! H; exact Set.disjoint_left.mp dis (weak_visible hp hu) (hu.trans_lt H : u ∈ visible q)
  obtain ⟨x,hx,a,b,ha,hb',hab,rfl⟩ := mem_spike.mp h
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left he ha,mul_le_mul_of_nonneg_left (hb x hx) hb',congrArg (· * ⟪u,p⟫_ℝ) hab]

private theorem support_interior_lt {K : Set E} {p u y : E} (hu : 0 < ‖u‖)
    (hs : ∀ x ∈ K, ⟪u,x⟫_ℝ ≤ ⟪u,p⟫_ℝ) (hy : y ∈ interior K) : ⟪u,y⟫_ℝ < ⟪u,p⟫_ℝ := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let t := ε/(2*‖u‖); have ht : 0 < t := by dsimp [t]; positivity
  have hlen : t*‖u‖ = ε/2 := by dsimp [t]; field_simp
  have hm : y+t • u ∈ Metric.ball y ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg ht.le,hlen]; linarith
  have H := hs _ (he hm); rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at H
  linarith only [H,mul_pos ht (sq_pos_of_pos hu)]

/-- At a normalized apex, and only claiming this under disjoint *open* normal cones,
illumination of the body by a unit ray is exactly a strict hit of the ball. -/
theorem illuminates_iff_apexHit {s : Finset E} {p v : E} (hp : 1 < ‖p‖) (hv : ‖v‖ = 1)
    (hd : ∀ q ∈ s, p ≠ q → Disjoint (visible p) (visible q)) : Illuminates (body s) p v ↔ ApexHit p v := by
  refine ⟨?_,apexHit_illuminates s hp hv⟩
  rintro ⟨a,ha,hint⟩
  by_contra! h
  let d := ⟪p,v⟫_ℝ; let t := max 0 (-d); let u := p+t • v
  have hp₀ : 0 < ‖p‖ := by linarith
  have hn : -√(‖p‖^2-1) ≤ d := le_of_not_gt h
  have he : 1 ≤ ‖u‖ ∧ ‖u‖ ≤ ⟪u,p⟫_ℝ ∧ 0 ≤ ⟪u,v⟫_ℝ := by
    rcases le_total 0 d with hd₀ | hd₀
    · have hzero : u=p := by simp [u,t,max_eq_left (neg_nonpos.mpr hd₀)]
      rw [hzero,real_inner_self_eq_norm_sq]; exact ⟨hp.le,by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hp.le)],hd₀⟩
    · have ht : t = -d := max_eq_right (neg_nonneg.mpr hd₀)
      have hu₀ : 0 ≤ t := le_max_left ..
      have H := norm_add_sq_real p (t • v)
      rw [real_inner_smul_right,norm_smul_of_nonneg hu₀,hv,mul_one] at H
      change ‖u‖^2 = ‖p‖^2 + 2*(t*d)+t^2 at H
      have hd₂ := sq_le_sq₀ (neg_nonneg.mpr hd₀) (sqrt_nonneg (‖p‖^2-1)) |>.mpr (show -d ≤ √(‖p‖^2-1) by linarith)
      rw [sq_sqrt (by nlinarith : 0 ≤ ‖p‖^2-1)] at hd₂
      have hnorm : 1 ≤ ‖u‖ := by nlinarith [norm_nonneg u]
      refine ⟨hnorm,?_,?_⟩
      · change ‖u‖ ≤ ⟪p+t • v,p⟫_ℝ
        rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm p v]
        change ‖u‖ ≤ ‖p‖^2+t*d; rw [ht] at H ⊢
        nlinarith only [H,mul_nonneg (norm_nonneg u) (sub_nonneg.mpr hnorm)]
      · change 0 ≤ ⟪p+t • v,v⟫_ℝ; rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv]
        change 0 ≤ d+t*1^2; linarith
  have H := support_interior_lt (by linarith [he.1] : 0 < ‖u‖) (support_weak_visible hp hd he.2.1) hint
  rw [inner_add_right,real_inner_smul_right] at H; linarith only [H,mul_nonneg ha.le he.2.2]

#print axioms illuminates_iff_apexHit
end
end CapBody
