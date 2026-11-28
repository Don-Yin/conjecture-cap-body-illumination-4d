import CapBody.Spikes
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Separation.Connected

/-! A convex union may be presented with redundant spikes. Extract a subfamily giving the
same body and disjoint **open** base caps, without assuming (2) for arbitrary presentations. -/
namespace CapBody
open Set Real
open scoped InnerProductSpace
noncomputable section

/-- Off the unit sphere too: the indicated apex beats the whole unit ball in this normal direction. -/
def visible (p : E) : Set E := {u | ‖u‖ < ⟪u,p⟫_ℝ}

private theorem visible_convex (p : E) : Convex ℝ (visible p) := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb _
  change ‖a • x + b • y‖ < ⟪a • x + b • y,p⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc
    _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le ..
    _ = _ := by rw [norm_smul_of_nonneg ha.le, norm_smul_of_nonneg hb.le]
    _ < _ := add_lt_add (mul_lt_mul_of_pos_left hx ha) (mul_lt_mul_of_pos_left hy hb)

private def win (s : Finset E) (p : E) : Set E := {u | ∀ q ∈ s, q ≠ p → ⟪u,q⟫_ℝ < ⟪u,p⟫_ℝ}

private theorem open_win (s : Finset E) (p : E) : IsOpen (win s p) := by
  classical
  have e : win s p = ⋂ q ∈ s.erase p, {u : E | ⟪u,q⟫_ℝ < ⟪u,p⟫_ℝ} := by
    ext u; simp [win]; grind
  rw [e]
  exact isOpen_biInter_finset fun q _ => isOpen_lt (by fun_prop) (by fun_prop)

private theorem disjoint_win {s : Finset E} {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q) :
    Disjoint (win s p) (win s q) := Set.disjoint_left.mpr fun _ hu hv => (hu q hq hne.symm).asymm (hv p hp hne)

private theorem ball_bound {y : E} (hy : y ∈ ball) (u : E) : ⟪u,y⟫_ℝ ≤ ‖u‖ :=
  (real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left (mem_ball.mp hy) (norm_nonneg u))

/-- A supporting face strictly above the ball contains only members of the finite list. -/
private theorem mem_support {s : Finset E} {u x : E} {M : ℝ} (hM : ‖u‖ < M)
    (hmax : ∀ p ∈ s, ⟪u,p⟫_ℝ ≤ M) (hx : x ∈ body s) (he : ⟪u,x⟫_ℝ = M) : x ∈ s := by
  rcases mem_body.mp hx with hy | ⟨p,hp,hs⟩
  · linarith [ball_bound hy u]
  obtain ⟨y,hy,a,b,ha,hb,hab,eq⟩ := mem_spike.mp hs
  rw [← eq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at he
  have bz : b = 0 := by
    by_contra! hn
    have h := mul_lt_mul_of_pos_left ((ball_bound hy u).trans_lt hM) (lt_of_le_of_ne hb (Ne.symm hn))
    nlinarith only [h, mul_le_mul_of_nonneg_left (hmax p hp) ha, he, congrArg (· * M) hab]
  have : p = x := by simpa [bz, show a = 1 by linarith] using eq
  exact this ▸ hp

private theorem exists_winner {s : Finset E} (hc : Convex ℝ (body s)) {p u : E} (hp : p ∈ s)
    (hu : u ∈ visible p) : ∃ q ∈ s, u ∈ win s q := by
  obtain ⟨q,hq,hm⟩ := s.exists_max_image (fun x => ⟪u,x⟫_ℝ) ⟨p,hp⟩
  refine ⟨q,hq,fun r hr hne => (hm r hr).lt_of_ne ?_⟩
  intro heq
  have hs : segment ℝ r q ⊆ (s : Set E) := by
    intro x hx
    apply mem_support (lt_of_lt_of_le hu (hm p hp)) hm
    · exact hc.segment_subset (mem_body.mpr (.inr ⟨r,hr,apex_mem _⟩))
        (mem_body.mpr (.inr ⟨q,hq,apex_mem _⟩)) hx
    · obtain ⟨a,b,_,_,hab,rfl⟩ := hx
      simp only [inner_add_right, real_inner_smul_right, heq, ← add_mul, hab, one_mul]
  have hi := (convex_segment (𝕜 := ℝ) r q).isPreconnected.infinite_of_nontrivial
    ⟨r,left_mem_segment ..,q,right_mem_segment ..,hne⟩
  exact hi (s.finite_toSet.subset hs)

/-- The strict maximizer cannot change on the convex cone of normals seeing a fixed apex. -/
private theorem constant_winner {s : Finset E} (hc : Convex ℝ (body s)) {p q u : E} (hp : p ∈ s)
    (hq : q ∈ s) (hu : u ∈ visible p) (hw : u ∈ win s q) : visible p ⊆ win s q := by
  classical
  let others := ⋃ r ∈ s.erase q, win s r
  have ho : IsOpen others := isOpen_iUnion fun _ => isOpen_iUnion fun _ => open_win ..
  have hd : Disjoint (win s q) others := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨r,hr,hh⟩ : ∃ r ∈ s.erase q, x ∈ win s r := by simpa [others] using hx'
    obtain ⟨hn,hr⟩ := Finset.mem_erase.mp hr
    exact Set.disjoint_left.mp (disjoint_win hq hr hn.symm) hx hh
  apply (visible_convex p).isPreconnected.subset_left_of_subset_union (open_win ..) ho hd _ ⟨u,hu,hw⟩
  intro x hx
  obtain ⟨r,hr,hw'⟩ := exists_winner hc hp hx
  by_cases he : r = q
  · exact Or.inl (he ▸ hw')
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨r,Finset.mem_erase.mpr ⟨he,hr⟩,hw'⟩)

private theorem support_point (u : E) : ∃ y ∈ ball, ⟪u,y⟫_ℝ = ‖u‖ := by
  by_cases he : u = 0
  · subst u; exact ⟨0,mem_ball.mpr (by simp),by simp⟩
  have hn := norm_ne_zero_iff.mpr he
  refine ⟨‖u‖⁻¹ • u,mem_ball.mpr (by simp [norm_smul,hn]),?_⟩
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

/-- If a spike never beats another one outside the ball, it can be removed. -/
private theorem dominated {p q : E} (h : ∀ u ∈ visible p, ⟪u,p⟫_ℝ ≤ ⟪u,q⟫_ℝ) : spike p ⊆ spike q := by
  apply convexHull_min _ (convex_convexHull ..)
  apply insert_subset _ (ball_subset_spike q)
  by_contra hn
  obtain ⟨L,c,hs,hp⟩ := geometric_hahn_banach_closed_point (convex_convexHull ..) (compact_spike q).isClosed hn
  let u := (InnerProductSpace.toDual ℝ E).symm L
  have hr (x : E) : ⟪u,x⟫_ℝ = L x := InnerProductSpace.toDual_symm_apply
  obtain ⟨y,hy,he⟩ := support_point u
  have hu : u ∈ visible p := by
    change ‖u‖ < ⟪u,p⟫_ℝ; rw [← he, hr, hr]; exact (hs _ (ball_subset_spike q hy)).trans hp
  have hle := h u hu; rw [hr, hr] at hle
  linarith [hs _ (apex_mem q)]

/-- Every representable body has a finite presentation whose base-cap interiors are disjoint. -/
theorem normalized_presentation {K : Set E} (hK : IsCapBody K) :
    ∃ t : Finset E, (∀ p ∈ t, 1 < ‖p‖) ∧ K = body t ∧
      ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q) := by
  classical
  obtain ⟨s,he,eq⟩ := capBody_presentation hK
  have hc : Convex ℝ (body s) := eq ▸ hK.1
  let t := s.filter (fun q => ∃ u ∈ visible q, u ∈ win s q)
  have hsub : t ⊆ s := Finset.filter_subset ..
  have hkeep (p) (hp : p ∈ s) : ∃ q ∈ t, spike p ⊆ spike q := by
    have hv : p ∈ visible p := by
      change ‖p‖ < ⟪p,p⟫_ℝ; rw [real_inner_self_eq_norm_sq]; nlinarith [he p hp]
    obtain ⟨q,hq,hw⟩ := exists_winner hc hp hv
    have hdom (u : E) (hu : u ∈ visible p) : ⟪u,p⟫_ℝ ≤ ⟪u,q⟫_ℝ := by
      by_cases heq : p = q
      · simp [heq]
      · exact (constant_winner hc hp hq hv hw hu p hp heq).le
    exact ⟨q, Finset.mem_filter.mpr ⟨hq,p,lt_of_lt_of_le hv (hdom p hv),hw⟩, dominated hdom⟩
  refine ⟨t,fun p hp => he p (hsub hp),eq.trans ?_,?_⟩
  · ext x; rw [mem_body,mem_body]; constructor
    · rintro (b | ⟨p,hp,hx⟩)
      · exact Or.inl b
      · obtain ⟨q,hq,hs⟩ := hkeep p hp
        exact Or.inr ⟨q,hq,hs hx⟩
    · rintro (b | ⟨p,hp,hx⟩)
      · exact Or.inl b
      · exact Or.inr ⟨p,hsub hp,hx⟩
  · intro p hp q hq hne
    obtain ⟨hp',u,hu,hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq',v,hv,hw'⟩ := Finset.mem_filter.mp hq
    exact (disjoint_win hp' hq' hne).mono (constant_winner hc hp' hp' hu hw)
      (constant_winner hc hq' hq' hv hw')

/-- If open base caps are disjoint, the apex-to-apex segment intersects the closed ball.
A tangent segment is allowed. -/
theorem segment_meets_ball {p q : E} (hd : Disjoint (visible p) (visible q)) :
    ∃ x ∈ segment ℝ p q, x ∈ ball := by
  by_contra! hn
  have hsep : Disjoint ball (segment ℝ p q) := Set.disjoint_left.mpr fun _ hb hs => hn _ hs hb
  have hclosed : IsClosed (segment ℝ p q) := by
    rw [← convexHull_pair]; exact ((finite_singleton q).insert p).isCompact_convexHull ℝ |>.isClosed
  obtain ⟨L,c,d,hb,hcd,hs⟩ := geometric_hahn_banach_compact_closed
    (convex_closedBall (0 : E) 1) (isCompact_closedBall ..) (convex_segment p q) hclosed hsep
  let u := (InnerProductSpace.toDual ℝ E).symm L
  have hr (x : E) : ⟪u,x⟫_ℝ = L x := InnerProductSpace.toDual_symm_apply
  obtain ⟨y,hy,he⟩ := support_point u
  have h (a : E) (ha : a ∈ segment ℝ p q) : u ∈ visible a := by
    change ‖u‖ < ⟪u,a⟫_ℝ; rw [← he, hr, hr]; exact ((hb y hy).trans hcd).trans (hs a ha)
  exact Set.disjoint_left.mp hd (h p (left_mem_segment ..)) (h q (right_mem_segment ..))

#print axioms normalized_presentation
#print axioms segment_meets_ball
end
end CapBody
