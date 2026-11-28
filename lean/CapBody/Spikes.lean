import CapBody.Targets
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! Spike geometry and the sufficient-direction criterion of Proposition 4.
`ApexHit` is strict: a tangent ray does not enter the open unit ball. -/
namespace CapBody
open Set Real
open scoped InnerProductSpace

noncomputable section

def spike (p : E) : Set E := convexHull ℝ (insert p ball)

def body (s : Finset E) : Set E := ball ∪ ⋃ p ∈ s, spike p

theorem mem_body {s : Finset E} {x : E} : x ∈ body s ↔ x ∈ ball ∨ ∃ p ∈ s, x ∈ spike p := by
  simp [body]

theorem ball_subset_body (s : Finset E) : ball ⊆ body s := subset_union_left

theorem mem_ball {x : E} : x ∈ ball ↔ ‖x‖ ≤ 1 := by simp [ball]

theorem apex_mem (p : E) : p ∈ spike p := subset_convexHull ℝ _ (mem_insert _ _)

theorem ball_subset_spike (p : E) : ball ⊆ spike p :=
  (subset_insert p ball).trans (subset_convexHull ℝ _)

theorem mem_spike {x p : E} : x ∈ spike p ↔ ∃ y ∈ ball, x ∈ segment ℝ p y := by
  have hn : ball.Nonempty := ⟨0, mem_ball.mpr (by simp)⟩
  have hc : Convex ℝ ball := convex_closedBall _ _
  rw [spike, convexHull_insert hn, hc.convexHull_eq, convexJoin_singleton_left]
  simp

theorem compact_spike (p : E) : IsCompact (spike p) := by
  let f : ℝ × E → E := fun z => z.1 • p + (1 - z.1) • z.2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have heq : spike p = f '' (Icc 0 1 ×ˢ ball) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, a, b, ha, hb, hab, rfl⟩ := mem_spike.mp hx
      refine ⟨(a, y), ⟨⟨ha, by linarith⟩, hy⟩, ?_⟩
      change a • p + (1-a) • y = _
      rw [show 1 - a = b by linarith]
    · rintro ⟨⟨a,y⟩, ⟨⟨ha,ha'⟩,hy⟩, rfl⟩
      exact mem_spike.mpr ⟨y, hy, a, 1-a, ha, sub_nonneg.mpr ha', by ring, rfl⟩
  rw [heq]
  exact (isCompact_Icc.prod (isCompact_closedBall (0 : E) 1)).image hf

theorem closed_body (s : Finset E) : IsClosed (body s) :=
  Metric.isClosed_closedBall.union (s.finite_toSet.isClosed_biUnion fun p _ => (compact_spike p).isClosed)

theorem capBody_presentation {K : Set E} (h : IsCapBody K) :
    ∃ s : Finset E, (∀ p ∈ s, 1 < ‖p‖) ∧ K = body s := by
  classical
  obtain ⟨_, n, p, hp, rfl⟩ := h
  refine ⟨Finset.univ.image p, ?_, ?_⟩
  · simpa using hp
  · ext x
    simp [mem_body, spike]

/-- Open complementary cap written without dividing by the apex norm. -/
def ApexHit (p v : E) : Prop := ⟪p, v⟫_ℝ < -√(‖p‖^2 - 1)

/-- For a unit direction this is exactly the open cap about the **negative** normalized apex. -/
theorem apexHit_iff_open {p v : E} (hp : 1 < ‖p‖) :
    ApexHit p v ↔ cos (π/2 - arccos ‖p‖⁻¹) < ⟪-(‖p‖⁻¹ • p), v⟫_ℝ := by
  have hn : 0 < ‖p‖ := by linarith
  have hsq : 0 ≤ ‖p‖^2 - 1 := by nlinarith
  have h : 0 ≤ 1 - (‖p‖⁻¹)^2 := by
    rw [inv_pow]; have : 1 ≤ ‖p‖^2 := by linarith
    linarith [inv_le_one_of_one_le₀ this]
  have hs : √(1 - (‖p‖⁻¹)^2) * ‖p‖ = √(‖p‖^2 - 1) := by
    have hh := Real.sq_sqrt h
    have hh' : (√(1 - (‖p‖⁻¹)^2) * ‖p‖)^2 = ‖p‖^2 - 1 := by
      rw [mul_pow, hh]; field_simp
    nlinarith [Real.sq_sqrt hsq, Real.sqrt_nonneg (‖p‖^2 - 1),
      mul_nonneg (Real.sqrt_nonneg (1 - (‖p‖⁻¹)^2)) hn.le]
  rw [ApexHit, cos_pi_div_two_sub, sin_arccos, inner_neg_left, real_inner_smul_left,
    ← div_eq_inv_mul, ← neg_div, lt_div_iff₀ hn, hs]
  constructor <;> intro hlt <;> linarith

private theorem enters_open {s : Finset E} {p v : E} (hv : ‖v‖ = 1)
    (hn : ⟪p,v⟫_ℝ < 0) (hq : ‖p‖^2 - ⟪p,v⟫_ℝ^2 < 1) : Illuminates (body s) p v := by
  let t : ℝ := -⟪p,v⟫_ℝ
  have ht : 0 < t := neg_pos.mpr hn
  refine ⟨t, ht, ?_⟩
  have he : ‖p + t • v‖^2 < 1 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv, mul_one]
    dsimp [t]; linarith
  apply interior_mono (s := Metric.ball 0 1) (fun x hx => ball_subset_body s (Metric.ball_subset_closedBall hx))
  rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right]
  nlinarith [norm_nonneg (p + t • v)]

/-- Strict hits enter the open ball, not just the interior of an unspecified cone. -/
theorem apexHit_illuminates (s : Finset E) {p v : E} (hp : 1 < ‖p‖) (hv : ‖v‖ = 1)
    (h : ApexHit p v) : Illuminates (body s) p v := by
  have hq : 0 ≤ ‖p‖^2 - 1 := by nlinarith
  have hh : √(‖p‖^2 - 1) < -⟪p,v⟫_ℝ := by dsimp [ApexHit] at h; linarith
  have hn := lt_of_le_of_lt (Real.sqrt_nonneg _) hh
  apply enters_open hv (by linarith)
  nlinarith [Real.sq_sqrt hq, sq_lt_sq' (by linarith [Real.sqrt_nonneg (‖p‖^2-1)]) hh]

/-- The inward radial direction strictly hits its own apex (also used after random rotation). -/
theorem radial_patch {p : E} (hp : 1 < ‖p‖) :
    ‖-(‖p‖⁻¹ • p)‖ = 1 ∧ ApexHit p (-(‖p‖⁻¹ • p)) := by
  have hn : 0 < ‖p‖ := by linarith
  constructor
  · simp [norm_smul, hn.ne']
  · unfold ApexHit
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h : ‖p‖⁻¹ * ‖p‖^2 = ‖p‖ := by field_simp
    rw [h, neg_lt_neg_iff]
    exact (Real.sqrt_lt (by nlinarith) hn.le).mpr (by linarith)

/-- A sufficient form of Proposition 4: cover the sphere by inward hemispheres and hit the apices. -/
theorem illuminate_body {s d : Finset E} (hc : Convex ℝ (body s)) (hp : ∀ p ∈ s, 1 < ‖p‖)
    (hu : ∀ v ∈ d, ‖v‖ = 1) (hin : ∀ x : E, ‖x‖ = 1 → ∃ v ∈ d, ⟪x,v⟫_ℝ < 0)
    (hcap : ∀ p ∈ s, ∃ v ∈ d, ApexHit p v) :
    ∀ x ∈ frontier (body s), ∃ v ∈ d, Illuminates (body s) x v := by
  intro x hx
  have hK : x ∈ body s := (closed_body s).frontier_subset hx
  have hball (hxB : x ∈ ball) : ∃ v ∈ d, Illuminates (body s) x v := by
    have hxN : ‖x‖ = 1 := by
      apply (mem_ball.mp hxB).antisymm
      by_contra! h
      have ho : x ∈ Metric.ball 0 1 := by simpa using h
      have hi : x ∈ interior (body s) := interior_mono (s := Metric.ball 0 1)
        (fun z hz => ball_subset_body s (Metric.ball_subset_closedBall hz)) (by simpa only [Metric.isOpen_ball.interior_eq] using ho)
      exact hx.2 hi
    obtain ⟨v,hv,hxv⟩ := hin x hxN
    exact ⟨v,hv, enters_open (hu v hv) hxv (by nlinarith [sq_pos_of_neg hxv])⟩
  rcases mem_body.mp hK with hb | ⟨p,hp',hs⟩
  · exact hball hb
  obtain ⟨y,hy,a,b,ha,hb,hab,eq⟩ := mem_spike.mp hs
  rcases ha.eq_or_lt with ha | ha
  · have : y = x := by simpa [← ha, show b = 1 by linarith] using eq
    exact hball (this ▸ hy)
  obtain ⟨v,hv,hh⟩ := hcap p hp'
  obtain ⟨t,ht,hit⟩ := apexHit_illuminates s (hp p hp') (hu v hv) hh
  refine ⟨v,hv,a*t,mul_pos ha ht, ?_⟩
  have hcomb := hc.combo_interior_self_mem_interior hit (ball_subset_body s hy) ha hb hab
  rw [← eq]
  convert hcomb using 1; module

#print axioms apexHit_iff_open
#print axioms illuminate_body
end
end CapBody
