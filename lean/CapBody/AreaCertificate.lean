import CapBody.SphereAnalysis
import Mathlib.Data.Rat.Floor

/-! Verify the published area column against the real cap formula, not just the integer
price inequality. Shrink the angle by `3^15`, enclose its sine using the cubic remainder,
then restore the angle with the triple-angle identity. Every rounding is outward. -/
namespace CapBody
open Real

private structure Band where
  lo : ℚ
  hi : ℚ

private def Band.Holds (a : Band) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)
private def piBand : Band := ⟨3.14159265358979323846, 3.14159265358979323847⟩

private theorem pi_mem : piBand.Holds π := by
  have hl := Real.pi_gt_d20.le
  have hu := Real.pi_lt_d20.le
  norm_num [Band.Holds, piBand] at hl hu ⊢
  exact ⟨hl, hu⟩

-- Limit denominator growth without using machine arithmetic.
private def d : ℕ := 10 ^ 27
private def down (q : ℚ) : ℚ := (⌊q * d⌋ : ℤ) / (d : ℚ)
private def up (q : ℚ) : ℚ := -down (-q)

private theorem down_le (q : ℚ) : down q ≤ q :=
  (div_le_iff₀ (by decide : (0 : ℚ) < d)).mpr (Int.floor_le _)

private theorem le_up (q : ℚ) : q ≤ up q := by
  simpa [up] using neg_le_neg (down_le (-q))

private def triple (s : Band) : Band :=
  ⟨down (3*s.lo - 4*s.hi^3), up (3*s.hi - 4*s.lo^3)⟩

private theorem triple_mem (s : Band) (x : ℝ) (h : s.Holds (sin x)) : (triple s).Holds (sin (3*x)) := by
  have hl : (s.lo:ℝ)^3 ≤ sin x ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h.1
  have hh : sin x ^ 3 ≤ (s.hi:ℝ)^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h.2
  have hd : ((down (3*s.lo - 4*s.hi^3) : ℚ) : ℝ) ≤ 3*(s.lo:ℝ) - 4*(s.hi:ℝ)^3 := by exact_mod_cast down_le _
  have hu : 3*(s.hi:ℝ) - 4*(s.lo:ℝ)^3 ≤ ((up (3*s.hi - 4*s.lo^3) : ℚ) : ℝ) := by exact_mod_cast le_up _
  rw [Real.sin_three_mul]
  exact ⟨hd.trans (by linarith [h.1]), le_trans (by linarith [h.2]) hu⟩

private def sinBand : ℕ → Band → Band
  | 0, a => ⟨a.lo - a.hi^3/6, a.hi⟩
  | n+1, a => triple (sinBand n ⟨a.lo/3, a.hi/3⟩)

private theorem sin_mem (n : ℕ) {a : Band} {x : ℝ} (h : a.Holds x) (hx : 0 ≤ x) :
    (sinBand n a).Holds (sin x) := by
  induction n generalizing a x with
  | zero =>
    have hc : x^3 ≤ (a.hi:ℝ)^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h.2
    constructor
    · change ((a.lo - a.hi^3/6 : ℚ) : ℝ) ≤ sin x
      push_cast; linarith [h.1, Real.sin_ge_sub_cube hx]
    · exact (Real.sin_le hx).trans h.2
  | succ n ih =>
    have hz : (⟨a.lo/3,a.hi/3⟩ : Band).Holds (x/3) := by
      constructor <;> push_cast <;> linarith [h.1,h.2]
    rw [sinBand]
    simpa only [show 3*(x/3) = x by ring] using triple_mem _ _ (ih hz (by positivity))

private def fraction (n : ℕ) : ℚ := n / 11520
private def cost (n : ℕ) : ℚ := n / (scale : ℚ)
private def twiceAngle (k : ℚ) : Band := ⟨2*k*piBand.lo, 2*k*piBand.hi⟩

/-- Clearing the positive denominator: `a ≤ area4 (kπ)` iff `sin (2kπ) ≤ 2π(k-a)`. -/
private def areaOK (r : Row) : Bool :=
  let k := fraction r.lo; let a := cost r.area
  decide (a ≤ k ∧ (sinBand 15 (twiceAngle k)).hi ≤ 2*(k-a)*piBand.lo)

private theorem areaOK_sound (r : Row) (h : areaOK r = true) :
    scaled r.area ≤ area4 (tick r.lo) := by
  let k := fraction r.lo
  let a := cost r.area
  obtain ⟨hak,hu⟩ : a ≤ k ∧ (sinBand 15 (twiceAngle k)).hi ≤ 2*(k-a)*piBand.lo := of_decide_eq_true h
  have hk : 0 ≤ (k:ℝ) := by dsimp [k,fraction]; positivity
  have ht : tick r.lo = (k:ℝ) * π := by dsimp [k,fraction,tick]; push_cast; ring
  have hz : (twiceAngle k).Holds (2*(k:ℝ)*π) := by
    constructor <;> dsimp [twiceAngle] <;> push_cast <;> gcongr
    · exact pi_mem.1
    · exact pi_mem.2
  have hsin := (sin_mem 15 hz (by positivity)).2
  have hlow : (a:ℝ) ≤ (k:ℝ) := by exact_mod_cast hak
  have hi : ((sinBand 15 (twiceAngle k)).hi : ℝ) ≤ 2*((k:ℝ)-(a:ℝ))*(piBand.lo:ℝ) := by exact_mod_cast hu
  have he := (hsin.trans hi).trans (mul_le_mul_of_nonneg_left pi_mem.1 (by linarith))
  have ha : scaled r.area = (a:ℝ) := by simp [scaled,a,cost]
  rw [ha, area4, ht, le_div_iff₀ pi_pos]
  rw [mul_assoc, sin_two_mul] at he
  linarith

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Every area lower bound in the unchanged mesh is below the exact real formula. -/
theorem area_column (r : Row) (hr : r ∈ gaugeRows) : scaled r.area ≤ area4 (tick r.lo) := by
  have checked : gaugeRows.all areaOK = true := by decide +kernel
  exact areaOK_sound r (List.all_eq_true.mp checked _ hr)

#print axioms area_column
end CapBody
