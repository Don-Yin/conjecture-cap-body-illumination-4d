import CapBody.SphereAnalysis
import Mathlib.Data.Rat.Floor

/-! Rational enclosures. The sine recurrence extends the public proof of the area column;
its inputs and all rounded endpoints are exact rationals, independent of the search program. -/
namespace CapBody.Cert
open Real

structure Band where
  lo : ℚ
  hi : ℚ

def Band.Holds (a : Band) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)
def pt (q : ℚ) : Band := ⟨q,q⟩
theorem pt_mem (q : ℚ) : (pt q).Holds (q : ℝ) := ⟨le_rfl,le_rfl⟩
def piB : Band := ⟨3.14159265358979323846, 3.14159265358979323847⟩
theorem pi_mem : piB.Holds π := by
  have hl := Real.pi_gt_d20.le; have hu := Real.pi_lt_d20.le
  norm_num [Band.Holds,piB] at hl hu ⊢; exact ⟨hl,hu⟩

instance : Add Band := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Sub Band := ⟨fun a b => ⟨a.lo-b.hi,a.hi-b.lo⟩⟩
private def extremes (a b c d : ℚ) := (min (min a b) (min c d),max (max a b) (max c d))
instance : Mul Band := ⟨fun a b => let p := extremes (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi); ⟨p.1,p.2⟩⟩

theorem Band.Holds.add {a b : Band} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) : (a+b).Holds (x+y) := by
  change ((a.lo+b.lo : ℚ) : ℝ) ≤ x+y ∧ x+y ≤ ((a.hi+b.hi : ℚ) : ℝ)
  push_cast; exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem Band.Holds.sub {a b : Band} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) : (a-b).Holds (x-y) := by
  change ((a.lo-b.hi : ℚ) : ℝ) ≤ x-y ∧ x-y ≤ ((a.hi-b.lo : ℚ) : ℝ)
  push_cast; exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

private theorem interpolate {a x b t L H : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hl : L ≤ a*t ∧ L ≤ b*t) (hu : a*t ≤ H ∧ b*t ≤ H) : L ≤ x*t ∧ x*t ≤ H := by
  rcases le_total 0 t with h | h
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right ha h), (mul_le_mul_of_nonneg_right hb h).trans hu.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hb h), (mul_le_mul_of_nonpos_right ha h).trans hu.1⟩

theorem Band.Holds.mul {a b : Band} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) : (a*b).Holds (x*y) := by
  let L : ℝ := ((a*b).lo : ℚ); let H : ℝ := ((a*b).hi : ℚ)
  have ends : ∀ u ∈ ({a.lo,a.hi} : Set ℚ), ∀ v ∈ ({b.lo,b.hi} : Set ℚ), L ≤ (u:ℝ)*v ∧ (u:ℝ)*v ≤ H := by
    intro u hu v hv
    change (((min (min _ _) (min _ _) : ℚ)) : ℝ) ≤ _ ∧ _ ≤ (((max (max _ _) (max _ _) : ℚ)) : ℝ)
    push_cast
    have hu' : u = a.lo ∨ u = a.hi := by simpa using hu
    have hv' : v = b.lo ∨ v = b.hi := by simpa using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> constructor <;> grind
  have side (u : ℚ) (hu : u ∈ ({a.lo,a.hi} : Set ℚ)) : L ≤ (u:ℝ)*y ∧ (u:ℝ)*y ≤ H := by
    have h₁ := ends u hu b.lo (by simp); have h₂ := ends u hu b.hi (by simp)
    simp only [mul_comm (u:ℝ)] at h₁ h₂ ⊢
    exact interpolate hb.1 hb.2 ⟨h₁.1,h₂.1⟩ ⟨h₁.2,h₂.2⟩
  have h₁ := side a.lo (by simp); have h₂ := side a.hi (by simp)
  exact interpolate ha.1 ha.2 ⟨h₁.1,h₂.1⟩ ⟨h₁.2,h₂.2⟩

private def d : ℕ := 10^27
private def down (q : ℚ) : ℚ := (⌊q*d⌋ : ℤ)/(d:ℚ)
private def up (q : ℚ) : ℚ := -down (-q)
private theorem down_le (q : ℚ) : down q ≤ q :=
  (div_le_iff₀ (by decide : (0:ℚ)<d)).mpr (Int.floor_le _)
private theorem le_up (q : ℚ) : q ≤ up q := by simpa [up] using neg_le_neg (down_le (-q))
private def triple (s : Band) : Band := ⟨down (3*s.lo-4*s.hi^3),up (3*s.hi-4*s.lo^3)⟩
private theorem triple_mem (s : Band) (x : ℝ) (h : s.Holds (sin x)) : (triple s).Holds (sin (3*x)) := by
  have hl := (Odd.strictMono_pow (by decide : Odd 3)).monotone h.1
  have hh := (Odd.strictMono_pow (by decide : Odd 3)).monotone h.2
  have hd : ((down (3*s.lo-4*s.hi^3) : ℚ) : ℝ) ≤ 3*(s.lo:ℝ)-4*(s.hi:ℝ)^3 := by exact_mod_cast down_le _
  have hu : 3*(s.hi:ℝ)-4*(s.lo:ℝ)^3 ≤ ((up (3*s.hi-4*s.lo^3) : ℚ) : ℝ) := by exact_mod_cast le_up _
  rw [Real.sin_three_mul]; exact ⟨hd.trans (by linarith [h.1]),le_trans (by linarith [h.2]) hu⟩

def sinB : ℕ → Band → Band
  | 0,a => ⟨a.lo-a.hi^3/6,a.hi⟩
  | n+1,a => triple (sinB n ⟨a.lo/3,a.hi/3⟩)

theorem sin_mem (n : ℕ) {a : Band} {x : ℝ} (h : a.Holds x) (hx : 0 ≤ x) : (sinB n a).Holds (sin x) := by
  induction n generalizing a x with
  | zero =>
    have hc : x^3 ≤ (a.hi:ℝ)^3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h.2
    constructor
    · change ((a.lo-a.hi^3/6 : ℚ) : ℝ) ≤ sin x; push_cast; linarith [h.1,Real.sin_ge_sub_cube hx]
    · exact (Real.sin_le hx).trans h.2
  | succ n ih =>
    have hz : (⟨a.lo/3,a.hi/3⟩ : Band).Holds (x/3) := by constructor <;> push_cast <;> linarith [h.1,h.2]
    rw [sinB]; simpa only [show 3*(x/3) = x by ring] using triple_mem _ _ (ih hz (by positivity))

def angle (k : ℚ) : Band := pt k * piB
theorem angle_mem (k : ℚ) : (angle k).Holds ((k:ℝ)*π) := (pt_mem k).mul pi_mem
def half : Band := angle (1/2)
theorem half_mem : half.Holds (π/2) := by
  unfold half; convert angle_mem (1/2) using 1; push_cast; ring
abbrev sine := sinB 16
def cosine (a : Band) := sine (half-a)
theorem cos_mem {a : Band} {x : ℝ} (h : a.Holds x) (hx : x ≤ π/2) : (cosine a).Holds (cos x) := by
  simpa only [cosine, sine, Real.sin_pi_div_two_sub] using sin_mem 16 (half_mem.sub h) (sub_nonneg.mpr hx)

def tickB (n : ℕ) : Band := angle ((n:ℚ)/11520)
theorem tick_mem (n : ℕ) : (tickB n).Holds (tick n) := by
  unfold tickB; convert angle_mem ((n:ℚ)/11520) using 1; unfold tick; push_cast; ring

def cost (n : ℕ) : ℚ := (n:ℚ)/(scale:ℚ)
theorem cost_eq (n : ℕ) : (cost n : ℝ) = scaled n := by simp [scaled,cost]

theorem known_le {a b : Band} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) (h : a.hi ≤ b.lo) : x ≤ y :=
  hx.2.trans ((show (a.hi:ℝ) ≤ (b.lo:ℝ) by exact_mod_cast h).trans hy.1)

end CapBody.Cert
