import CapBody.TwoFrameSpec
import CapBody.DelsarteNine

/-! `LargeCapLaw` of `TwoFrameSpec.lean`, and its use for normalized tips of radius `≥ cutoff`.
The packing input is `Delsarte.card_le_nine` alone: the certificate uses no coefficient table. -/
namespace CapBody.TwoFrames
open Real Set
open scoped InnerProductSpace
noncomputable section

/-- At most nine unit vectors of `E` with mutual inner products `≤ 1/8` (equality allowed,
empty family allowed, repeated labels with distinct indices excluded by the hypothesis itself). -/
theorem large_cap_law : LargeCapLaw :=
  fun s x hx hxy => Delsarte.card_le_nine s x hx hxy

theorem cutoff_nonneg : 0 ≤ cutoff := by
  unfold cutoff; linarith [arccos_nonneg (1/8 : ℝ)]

theorem cos_two_cutoff : cos (2 * cutoff) = 1/8 := by
  rw [show 2 * cutoff = arccos (1/8 : ℝ) by unfold cutoff; ring]
  exact cos_arccos (by norm_num) (by norm_num)

/-- Two tips with disjoint open base caps and both radii `≥ cutoff` have centers at inner
product `≤ 1/8`. Tangent caps and `radius = cutoff` are included. -/
theorem large_centers_inner {p q : E} (hp : 1 < ‖p‖) (hq : 1 < ‖q‖)
    (hd : Disjoint (visible p) (visible q)) (hrp : cutoff ≤ radius p) (hrq : cutoff ≤ radius q) :
    ⟪center p, center q⟫_ℝ ≤ 1/8 := by
  refine (center_separation hp hq hd).trans ?_
  rw [← cos_two_cutoff]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith [cutoff_nonneg])
    (by linarith [(radius_range hp).2, (radius_range hq).2]) (by linarith)

/-- Any proof of the interface statement bounds the number of large normalized tips. -/
theorem large_tips_card_of_law (law : LargeCapLaw) {t : Finset E} (ht : ∀ p ∈ t, 1 < ‖p‖)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    (t.filter fun p => cutoff ≤ radius p).card ≤ 9 := by
  apply law _ center
  · intro p hp; exact center_unit (ht p (Finset.mem_filter.mp hp).1)
  · intro p hp q hq hne
    obtain ⟨hp, hrp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hrq⟩ := Finset.mem_filter.mp hq
    exact large_centers_inner (ht p hp) (ht q hq) (hd p hp q hq hne) hrp hrq

/-- The same count as the total of the `1/100` terms on the right of `ScalarBudget`. -/
theorem large_tips_penalty_of_law (law : LargeCapLaw) {t : Finset E} (ht : ∀ p ∈ t, 1 < ‖p‖)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    ∑ p ∈ t, (if cutoff ≤ radius p then (1/100 : ℝ) else 0) ≤ 9/100 := by
  have h : ((t.filter fun p => cutoff ≤ radius p).card : ℝ) ≤ 9 := by
    exact_mod_cast large_tips_card_of_law law ht hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Unconditional forms. -/
theorem large_tips_card {t : Finset E} (ht : ∀ p ∈ t, 1 < ‖p‖)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    (t.filter fun p => cutoff ≤ radius p).card ≤ 9 :=
  large_tips_card_of_law large_cap_law ht hd

theorem large_tips_penalty {t : Finset E} (ht : ∀ p ∈ t, 1 < ‖p‖)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    ∑ p ∈ t, (if cutoff ≤ radius p then (1/100 : ℝ) else 0) ≤ 9/100 :=
  large_tips_penalty_of_law large_cap_law ht hd

#print axioms large_cap_law
#print axioms large_centers_inner
#print axioms large_tips_card_of_law
#print axioms large_tips_penalty_of_law
#print axioms large_tips_card
#print axioms large_tips_penalty
end
end CapBody.TwoFrames
