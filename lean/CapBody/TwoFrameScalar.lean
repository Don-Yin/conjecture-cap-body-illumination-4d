import CapBody.TwoFrameSpec
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-! The scalar inequality (1) of docs/frame-mixture.md for every real radius.

No coefficient table, no sampled radius and no assumed endpoint value is used.  Each branch of
`m5`/`m8` is rewritten as `G a b c d ρ = a + b ρ + c sin ρ cos ρ + d sin² ρ`.  Such a function is
bounded on an interval by the sign of its derivative (`G_le_right`) or of its second derivative
(`G_le_max`); the finitely many endpoint values reduce to rational bounds on `π`, `√15`, `√3`,
`arcsin (1/4)`, `arcsin (1/8)`, `arctan (2/5)` and `arctan (1/6)`, proved here from Mathlib's
Taylor bounds for `sin` and `cos`. -/
namespace CapBody.TwoFrames
open Real Set
noncomputable section

namespace Scalar

/-! ### Functions `a + b ρ + c sin ρ cos ρ + d sin² ρ` -/

/-- The common shape of every branch of the deficit. -/
def G (a b c d r : ℝ) : ℝ := a + b * r + c * (sin r * cos r) + d * sin r ^ 2

theorem G_hasDerivAt (a b c d x : ℝ) :
    HasDerivAt (G a b c d) (b + c * (cos x ^ 2 - sin x ^ 2) + d * (2 * sin x * cos x)) x := by
  have hs := hasDerivAt_sin x
  have hc := hasDerivAt_cos x
  have h1 : HasDerivAt (fun y : ℝ => a + b * y) (b * 1) x :=
    ((hasDerivAt_id' x).const_mul b).const_add a
  have h2 : HasDerivAt (fun y : ℝ => c * (sin y * cos y)) (c * (cos x * cos x + sin x * -sin x)) x :=
    (hs.mul hc).const_mul c
  have h3 : HasDerivAt (fun y : ℝ => d * sin y ^ 2) (d * (2 * sin x ^ (2 - 1) * cos x)) x := by
    simpa using (hs.pow 2).const_mul d
  have h : HasDerivAt (G a b c d)
      (b * 1 + c * (cos x * cos x + sin x * -sin x) + d * (2 * sin x ^ (2 - 1) * cos x)) x :=
    (h1.add h2).add h3
  exact h.congr_deriv (by ring)

/-- Nonnegative derivative on the open interval: the right endpoint dominates. -/
theorem G_le_right {a b c d r0 r1 : ℝ}
    (h : ∀ x ∈ Ioo r0 r1, 0 ≤ b + c * (cos x ^ 2 - sin x ^ 2) + d * (2 * sin x * cos x))
    {r : ℝ} (hr : r ∈ Icc r0 r1) : G a b c d r ≤ G a b c d r1 := by
  have hm : MonotoneOn (G a b c d) (Icc r0 r1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r0 r1)
      (fun x _ => (G_hasDerivAt a b c d x).continuousAt.continuousWithinAt)
      (fun x _ => (G_hasDerivAt a b c d x).hasDerivWithinAt)
      (by rw [interior_Icc]; exact h)
  exact hm hr (right_mem_Icc.mpr (hr.1.trans hr.2)) hr.2

/-- Nonnegative second derivative on the open interval: one of the two endpoints dominates. -/
theorem G_le_max {a b c d r0 r1 : ℝ}
    (h : ∀ x ∈ Ioo r0 r1, 0 ≤ 2 * d * (cos x ^ 2 - sin x ^ 2) - 4 * c * (sin x * cos x))
    {r : ℝ} (hr : r ∈ Icc r0 r1) : G a b c d r ≤ max (G a b c d r0) (G a b c d r1) := by
  have hd2 (x : ℝ) : HasDerivAt (fun y => b + c * (cos y ^ 2 - sin y ^ 2) + d * (2 * sin y * cos y))
      (2 * d * (cos x ^ 2 - sin x ^ 2) - 4 * c * (sin x * cos x)) x := by
    have e : (fun y => b + c * (cos y ^ 2 - sin y ^ 2) + d * (2 * sin y * cos y))
        = G (b + c) 0 (2 * d) (-(2 * c)) := by
      funext y; have := sin_sq_add_cos_sq y; simp only [G]; linear_combination c * this
    rw [e]
    exact (G_hasDerivAt (b + c) 0 (2 * d) (-(2 * c)) x).congr_deriv (by ring)
  have hcv : ConvexOn ℝ (Icc r0 r1) (G a b c d) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc r0 r1)
      (fun x _ => (G_hasDerivAt a b c d x).continuousAt.continuousWithinAt)
      (fun x _ => (G_hasDerivAt a b c d x).hasDerivWithinAt)
      (fun x _ => (hd2 x).hasDerivWithinAt)
      (by rw [interior_Icc]; exact h)
  have h01 : r0 ≤ r1 := hr.1.trans hr.2
  exact hcv.le_max_of_mem_Icc (left_mem_Icc.mpr h01) (right_mem_Icc.mpr h01) hr

/-! ### Rational bounds for the constants -/

theorem sqrt15_bounds : (3.8729 : ℝ) ≤ √15 ∧ √15 ≤ 3.873 :=
  ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
   (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)⟩

theorem sqrt3_lower : (1.732 : ℝ) ≤ √3 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem alpha_bounds : (0.2526 : ℝ) ≤ arcsin (1/4) ∧ arcsin (1/4) ≤ 0.2528 := by
  have hpi := Real.pi_gt_three
  constructor
  · rw [Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩]
    have h := Real.sin_bound (x := 0.2526) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2526)] at h
    have h2 := (abs_le.mp h).2
    linarith
  · rw [Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩]
    have h := Real.sin_ge_sub_cube (x := 0.2528) (by norm_num)
    linarith

theorem arcsin_eighth_bounds : 0 ≤ arcsin (1/8 : ℝ) ∧ arcsin (1/8 : ℝ) ≤ 0.1254 := by
  have hpi := Real.pi_gt_three
  refine ⟨Real.arcsin_nonneg.mpr (by norm_num), ?_⟩
  rw [Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩]
  have h := Real.sin_ge_sub_cube (x := 0.1254) (by norm_num)
  linarith

/-- A lower bound for `arctan` from a comparison of `sin` and `cos` at a small angle. -/
theorem le_arctan_of_sin_le {y x : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (h : sin y ≤ x * cos y) :
    y ≤ arctan x := by
  have hpi := Real.pi_gt_three
  have hc : 0 < cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : tan y ≤ x := by rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hc]; exact h
  calc y = arctan (tan y) := (Real.arctan_tan (by linarith) (by linarith)).symm
    _ ≤ arctan x := Real.arctan_le_arctan_iff.mpr ht

theorem arctan_le_self {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  have h := Real.le_tan (Real.arctan_nonneg.mpr hx) (Real.arctan_lt_pi_div_two x)
  rwa [Real.tan_arctan] at h

theorem delta_bounds : (0.38 : ℝ) ≤ arctan (2/5) ∧ arctan (2/5) ≤ 0.4 := by
  constructor
  · apply le_arctan_of_sin_le (by norm_num) (by norm_num)
    have h := Real.sin_bound (x := 0.38) (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.38)] at h
    have h2 := (abs_le.mp h).2
    have hc := Real.one_sub_sq_div_two_le_cos (x := 0.38)
    linarith
  · have := arctan_le_self (x := 2/5) (by norm_num)
    linarith

theorem arctan_sixth_bounds : (0.13 : ℝ) ≤ arctan (1/6) ∧ arctan (1/6) ≤ 1/6 := by
  constructor
  · apply le_arctan_of_sin_le (by norm_num) (by norm_num)
    have h := Real.sin_le (x := 0.13) (by norm_num)
    have hc := Real.one_sub_sq_div_two_le_cos (x := 0.13)
    linarith
  · exact arctan_le_self (by norm_num)

/-! ### Exact relations and values at the breakpoints -/

theorem sqrt_one_sub_sixteenth : √(1 - (1/4 : ℝ) ^ 2) = √15 / 4 := by
  rw [show (1 : ℝ) - (1/4) ^ 2 = 15 / 4 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- `β = π/4 + arcsin (1/4) / 2`. -/
theorem beta_eq : beta = π / 4 + arcsin (1/4) / 2 := by
  unfold beta
  rw [show (-(1:ℝ)/4) = -(1/4) by ring, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

theorem beta_trig : sin beta * cos beta = √15 / 8 ∧ cos beta ^ 2 = 3/8 := by
  have h2 : 2 * beta = π / 2 + arcsin (1/4) := by rw [beta_eq]; ring
  have hs : sin (2 * beta) = √15 / 4 := by
    rw [h2, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_arcsin,
      sqrt_one_sub_sixteenth]; ring
  have hc : cos (2 * beta) = -(1/4) := by
    rw [h2, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_arcsin (by norm_num) (by norm_num)]; ring
  rw [Real.sin_two_mul] at hs
  rw [Real.cos_two_mul] at hc
  exact ⟨by linarith, by linarith⟩

theorem tan_beta : tan beta = √15 / 3 := by
  obtain ⟨hsc, hc2⟩ := beta_trig
  have hc : cos beta ≠ 0 := by intro h; rw [h] at hc2; norm_num at hc2
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc]
  apply mul_right_cancel₀ hc
  linear_combination hsc - (√15 / 3) * hc2

/-- Values at `γ = π/2 - β`, where the simplex caps stop overlapping. -/
theorem gamma_trig :
    sin (π / 2 - beta) * cos (π / 2 - beta) = √15 / 8 ∧ sin (π / 2 - beta) ^ 2 = 3/8 := by
  obtain ⟨hsc, hc2⟩ := beta_trig
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  exact ⟨by linarith, hc2⟩

theorem arctan_trig (x : ℝ) :
    sin (arctan x) * cos (arctan x) = x / (1 + x ^ 2) ∧
      sin (arctan x) ^ 2 = x ^ 2 / (1 + x ^ 2) := by
  have hc := Real.cos_arctan_pos x
  have ht := Real.tan_arctan x
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at ht
  have hc2 := Real.cos_sq_arctan x
  refine ⟨?_, Real.sin_sq_arctan x⟩
  rw [ht, mul_assoc, ← sq, hc2]; ring

/-- The simplex clipping radius `arctan (5/2)` is reached at `r = arctan (2/5)`. -/
theorem delta_eq : π / 2 - arctan (5/2) = arctan (2/5) := by
  have h := Real.arctan_inv_of_pos (x := 5/2) (by norm_num)
  rw [show ((5:ℝ)/2)⁻¹ = 2/5 by norm_num] at h
  linarith

theorem delta_trig :
    sin (arctan (2/5)) * cos (arctan (2/5)) = 10/29 ∧ sin (arctan (2/5)) ^ 2 = 4/29 := by
  obtain ⟨h1, h2⟩ := arctan_trig (2/5)
  rw [h1, h2]; norm_num

theorem arctan_seven_fifths : arctan (7/5) = π / 4 + arctan (1/6) := by
  have h := Real.arctan_add (x := 1) (y := 1/6) (by norm_num)
  rw [Real.arctan_one] at h
  rw [h]; norm_num

theorem cutoff_eq : cutoff = π / 4 - arcsin (1/8) / 2 := by
  unfold cutoff; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; ring

theorem cutoff_trig : sin cutoff * cos cutoff ≤ 0.4960785 ∧ sin cutoff ^ 2 = 7/16 := by
  have h2 : 2 * cutoff = arccos (1/8) := by unfold cutoff; ring
  have hs : sin (2 * cutoff) = √(1 - (1/8) ^ 2) := by rw [h2, Real.sin_arccos]
  have hc : cos (2 * cutoff) = 1/8 := by
    rw [h2]; exact Real.cos_arccos (by norm_num) (by norm_num)
  have hsq : √(1 - (1/8 : ℝ) ^ 2) ≤ 0.992157 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  rw [Real.sin_two_mul] at hs
  rw [Real.cos_two_mul] at hc
  have := Real.sin_sq_add_cos_sq cutoff
  exact ⟨by linarith, by linarith⟩

theorem sin_sq_le_of_le_gamma {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ π / 2 - beta) : sin x ^ 2 ≤ 3/8 := by
  have hpi := Real.pi_gt_three
  obtain ⟨hα1, hα2⟩ := alpha_bounds
  have hβ := beta_eq
  have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h
  rw [Real.sin_pi_div_two_sub] at hle
  have hs0 : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  calc sin x ^ 2 ≤ cos beta ^ 2 := pow_le_pow_left₀ hs0 hle 2
    _ = 3/8 := beta_trig.2

/-! ### The branches of `missBound` -/

theorem pi_area4 (t : ℝ) : π * area4 t = t - sin t * cos t := by
  unfold area4; field_simp

theorem pi_pairLens_of_lt {b y : ℝ} (h : b < y) :
    π * pairLens b y = y - b - cos y * sin y + cos y ^ 2 * tan b := by
  unfold pairLens; rw [if_neg (not_le.mpr h)]; field_simp

theorem pairLens_of_le {b y : ℝ} (h : y ≤ b) : pairLens b y = 0 := by
  unfold pairLens; rw [if_pos h]

theorem missBound_of_lt {n p : ℕ} {b clip th r : ℝ} (h : sin r < th) :
    missBound n p b clip th r = 0 := by
  simp only [missBound, if_pos h]

theorem min_clip (r clip : ℝ) : min (π / 2 - r) clip = π / 2 - max r (π / 2 - clip) := by
  rcases le_total r (π / 2 - clip) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- Not below the hit threshold and overlapping hit caps.  The hit cap has radius `π/2 - ρ` with
`ρ = max r (π/2 - clip)`, so clipping is the constant branch `ρ = π/2 - clip`. -/
theorem pi_missBound_lens {n p : ℕ} {b clip th r : ℝ} (h : th ≤ sin r)
    (hb : max r (π / 2 - clip) < π / 2 - b) :
    π * missBound n p b clip th r =
      G (π - n * (π / 2) + p * (π / 2 - b)) ((n : ℝ) - p) ((n : ℝ) - p) (p * tan b)
        (max r (π / 2 - clip)) := by
  have hy : min (π / 2 - r) clip = π / 2 - max r (π / 2 - clip) := min_clip r clip
  have h1 := pi_area4 (π / 2 - max r (π / 2 - clip))
  have h2 := pi_pairLens_of_lt (b := b) (y := π / 2 - max r (π / 2 - clip)) (by linarith)
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at h1 h2
  simp only [missBound, if_neg (not_lt.mpr h), hy, G]
  linear_combination (-(n : ℝ)) * h1 + (p : ℝ) * h2

/-- Not below the hit threshold, unclipped and disjoint hit caps (equality `π/2 - r = b` included). -/
theorem pi_missBound_nolens {n p : ℕ} {b clip th r : ℝ} (h : th ≤ sin r)
    (hb : π / 2 - r ≤ b) (hc : π / 2 - r ≤ clip) :
    π * missBound n p b clip th r = π - n * (π / 2) + n * r + n * (sin r * cos r) := by
  have h1 := pi_area4 (π / 2 - r)
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at h1
  simp only [missBound, if_neg (not_lt.mpr h), min_eq_left hc, pairLens_of_le hb]
  linear_combination (-(n : ℝ)) * h1

theorem pi_m5_lens {r : ℝ} (h : 1/4 ≤ sin r) (hb : max r (arctan (2/5)) < π / 2 - beta) :
    π * m5 r = G (7 * π / 2 - 10 * beta) (-5) (-5) (10 * (√15 / 3)) (max r (arctan (2/5))) := by
  have h1 := pi_missBound_lens (n := 5) (p := 10) (b := beta) (clip := arctan (5/2)) (th := 1/4)
    (r := r) h (by rw [delta_eq]; exact hb)
  rw [delta_eq, tan_beta] at h1
  unfold m5; rw [h1]; unfold G; push_cast; ring

theorem pi_m5_nolens {r : ℝ} (h : 1/4 ≤ sin r) (hb : π / 2 - r ≤ beta)
    (hc : π / 2 - r ≤ arctan (5/2)) :
    π * m5 r = -(3 * π / 2) + 5 * r + 5 * (sin r * cos r) := by
  unfold m5; rw [pi_missBound_nolens h hb hc]; push_cast; ring

theorem pi_m8_lens {r : ℝ} (h : 1/2 ≤ sin r) (hb : max r (π / 2 - arctan (7/5)) < π / 4) :
    π * m8 r = G (3 * π) (-16) (-16) 24 (max r (π / 2 - arctan (7/5))) := by
  have h1 := pi_missBound_lens (n := 8) (p := 24) (b := π / 4) (clip := arctan (7/5)) (th := 1/2)
    (r := r) h (by linarith)
  rw [Real.tan_pi_div_four] at h1
  unfold m8; rw [h1]; unfold G; push_cast; ring

theorem pi_m8_nolens {r : ℝ} (h : 1/2 ≤ sin r) (hb : π / 2 - r ≤ π / 4)
    (hc : π / 2 - r ≤ arctan (7/5)) :
    π * m8 r = -(3 * π) + 8 * r + 8 * (sin r * cos r) := by
  unfold m8; rw [pi_missBound_nolens h hb hc]; push_cast; ring

/-! ### Bounds on the pieces -/

/-- Simplex caps overlapping and unclipped: `(5/6) π m5 - (27/5) π A` is convex on `[δ, γ]`. -/
theorem E3_le {r : ℝ} (h1 : arctan (2/5) ≤ r) (h2 : r ≤ π / 2 - beta) :
    G ((5/6) * (7 * π / 2 - 10 * beta)) (-287/30) (37/30) ((25/9) * √15) r ≤ -(1/10) := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  obtain ⟨hα1, hα2⟩ := alpha_bounds
  obtain ⟨hδ1, hδ2⟩ := delta_bounds
  obtain ⟨hq1, hq2⟩ := sqrt15_bounds
  have hβ := beta_eq
  obtain ⟨hd1, hd2⟩ := delta_trig
  obtain ⟨hg1, hg2⟩ := gamma_trig
  refine (G_le_max ?_ ⟨h1, h2⟩).trans (max_le ?_ ?_)
  · intro x hx
    have hs2 := sin_sq_le_of_le_gamma (by linarith [hx.1]) hx.2.le
    have hid := sin_sq_add_cos_sq x
    have hA : (0:ℝ) ≤ cos x ^ 2 - sin x ^ 2 - 1/4 := by linarith
    nlinarith [sq_nonneg (sin x - cos x), mul_nonneg (sub_nonneg.mpr hq1) hA]
  · simp only [G]; rw [hd1, hd2]; linarith
  · simp only [G]; rw [hg1, hg2]; linarith

/-- Axis caps overlapping: `π m8` is convex in the complementary radius on `[π/6, γ]`. -/
theorem L8_le {ρ : ℝ} (h1 : π / 6 ≤ ρ) (h2 : ρ ≤ π / 2 - beta) :
    G (3 * π) (-16) (-16) 24 ρ ≤ 3/20 := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  obtain ⟨hα1, hα2⟩ := alpha_bounds
  obtain ⟨hq1, hq2⟩ := sqrt15_bounds
  have hq3 := sqrt3_lower
  have hβ := beta_eq
  obtain ⟨hg1, hg2⟩ := gamma_trig
  refine (G_le_max ?_ ⟨h1, h2⟩).trans (max_le ?_ ?_)
  · intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hs2 := sin_sq_le_of_le_gamma hx0.le hx.2.le
    have hid := sin_sq_add_cos_sq x
    have hs0 : 0 ≤ sin x := (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [hx.2])).le
    have hc0 : 0 ≤ cos x := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hx.2]⟩).le
    nlinarith [mul_nonneg hs0 hc0]
  · simp only [G]; rw [Real.sin_pi_div_six, Real.cos_pi_div_six]; linarith
  · simp only [G]; rw [hg1, hg2]; linarith

/-- Simplex caps disjoint, axis caps overlapping: the deficit increases up to `π/4`. -/
theorem E6_deriv_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    0 ≤ -39/10 + 69/10 * (cos x ^ 2 - sin x ^ 2) + 4 * (2 * sin x * cos x) := by
  have hpi := Real.pi_gt_three
  have hs0 : 0 ≤ sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hsc : sin x ≤ cos x := by
    have ha := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
    have hb := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
    rw [Real.sin_pi_div_four] at ha
    rw [Real.cos_pi_div_four] at hb
    linarith
  have hid := sin_sq_add_cos_sq x
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hsc), mul_nonneg (hs0.trans hsc) (sub_nonneg.mpr hsc),
    mul_nonneg hs0 (hs0.trans hsc)]

theorem E6_cutoff : G (-(3 * π / 4)) (-39/10) (69/10) 4 cutoff ≤ 0 := by
  have hpi := Real.pi_gt_d6
  obtain ⟨-, he⟩ := arcsin_eighth_bounds
  have hτ := cutoff_eq
  obtain ⟨ht1, ht2⟩ := cutoff_trig
  simp only [G]; rw [ht2]; linarith

theorem E6_quarter : G (-(3 * π / 4)) (-39/10) (69/10) 4 (π / 4) ≤ π / 100 := by
  have hpi := Real.pi_gt_d6
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [G]; rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; nlinarith

/-- Both frames with disjoint hit caps (`r ≥ π/4`); the maximum is interior to this piece. -/
theorem last_piece {r : ℝ} (h1 : π / 4 ≤ r) (h2 : r ≤ π / 2) :
    r / 10 + 109/10 * (sin r * cos r) ≤ 176/100 * π := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hx0 : 0 ≤ r - π / 4 := by linarith
  have hx1 : r - π / 4 ≤ 0.79 := by linarith
  have hsc : sin r * cos r = 1/2 - sin (r - π / 4) ^ 2 := by
    have h := Real.cos_sub_pi_div_two (2 * r)
    rw [show 2 * r - π / 2 = 2 * (r - π / 4) by ring, Real.cos_two_mul, Real.sin_two_mul] at h
    have := Real.sin_sq_add_cos_sq (r - π / 4)
    linarith
  have hsin := Real.sin_ge_sub_cube hx0
  have hx2 : (r - π / 4) ^ 2 ≤ 0.64 := by nlinarith
  have hx3 : (r - π / 4) ^ 3 ≤ 0.64 * (r - π / 4) := by nlinarith
  have hlow : 0.89 * (r - π / 4) ≤ sin (r - π / 4) := by linarith
  have hsq : (0.89 * (r - π / 4)) ^ 2 ≤ sin (r - π / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  rw [hsc]
  nlinarith [sq_nonneg (r - π / 4 - 1/170), sq_nonneg (r - π / 4)]

end Scalar

open Scalar in
/-- Inequality (1) of docs/frame-mixture.md in a stronger form: on the closed range of radii, and
with the `1/100` term only strictly above the cutoff.  At `r = cutoff` this is the left-hand limit
of (1), where the term is not yet available; at `sin r = 1/4` and `sin r = 1/2` the definitions
already take the larger (miss-bound) branch. -/
theorem scalar_budget_closed {r : ℝ} (hr : r ∈ Icc 0 (π / 2)) :
    (5 * m5 r + m8 r) / 6 ≤ (27/5) * area4 r + (if cutoff < r then 1/100 else 0) := by
  obtain ⟨hr0, hr2⟩ := hr
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hpos := Real.pi_pos
  obtain ⟨hα1, hα2⟩ := alpha_bounds
  obtain ⟨hδ1, hδ2⟩ := delta_bounds
  obtain ⟨ha1, ha2⟩ := arctan_sixth_bounds
  obtain ⟨hq1, hq2⟩ := sqrt15_bounds
  have hβ := beta_eq
  have hy8 := arctan_seven_fifths
  have hy5 := delta_eq
  have hτ := cutoff_eq
  have he0 : 0 < arcsin (1/8 : ℝ) := Real.arcsin_pos.mpr (by norm_num)
  have hind : (0:ℝ) ≤ (if cutoff < r then (1/100:ℝ) else 0) := by split_ifs <;> norm_num
  have hpind := mul_nonneg hpos.le hind
  have hA := pi_area4 r
  have hsin0 : 0 ≤ sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith)
  -- multiply inequality (1) by π
  refine le_of_mul_le_mul_left ?_ hpos
  rw [show π * ((5 * m5 r + m8 r) / 6) = (5 * (π * m5 r) + π * m8 r) / 6 by ring,
    show π * ((27/5) * area4 r + (if cutoff < r then (1/100:ℝ) else 0))
      = (27/5) * (π * area4 r) + π * (if cutoff < r then (1/100:ℝ) else 0) by ring, hA]
  by_cases h14 : sin r < 1/4
  · -- both frames hit the tip
    rw [show m5 r = 0 from missBound_of_lt h14, show m8 r = 0 from missBound_of_lt (by linarith)]
    have h1 : sin r * cos r ≤ r :=
      calc sin r * cos r ≤ sin r * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one r) hsin0
        _ = sin r := mul_one _
        _ ≤ r := Real.sin_le hr0
    linarith
  · have h14' : (1/4:ℝ) ≤ sin r := not_lt.mp h14
    have hαr : arcsin (1/4) ≤ r :=
      (Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩ ⟨by linarith, hr2⟩).mpr h14'
    by_cases h12 : sin r < 1/2
    · -- only the simplex can miss: clipped caps, then overlapping caps
      have hr6 : r < π / 6 := by
        by_contra hcon
        have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hr2 (not_lt.mp hcon)
        rw [Real.sin_pi_div_six] at h; linarith
      have h5 := pi_m5_lens h14' (max_lt (by linarith) (by linarith))
      rw [show m8 r = 0 from missBound_of_lt h12, h5]
      rcases le_total r (arctan (2/5)) with hrd | hrd
      · -- clipped: the miss bound is constant and the area term is smallest at `sin r = 1/4`
        rw [max_eq_right hrd]
        have hmono := G_le_right (a := 0) (b := 1) (c := -1) (d := 0) (r0 := arcsin (1/4)) (r1 := r)
          (fun x _ => by nlinarith [sin_sq_add_cos_sq x, sq_nonneg (sin x)]) (left_mem_Icc.mpr hαr)
        obtain ⟨hd1, hd2⟩ := delta_trig
        simp only [G] at hmono ⊢
        rw [Real.sin_arcsin (by norm_num) (by norm_num), Real.cos_arcsin,
          sqrt_one_sub_sixteenth] at hmono
        rw [hd1, hd2]
        linarith
      · rw [max_eq_left hrd]
        have h3 := E3_le hrd (by linarith)
        simp only [G] at h3 ⊢
        linarith
    · have h12' : (1/2:ℝ) ≤ sin r := not_lt.mp h12
      have hr6 : π / 6 ≤ r := by
        by_contra hcon
        have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith)
          (not_le.mp hcon)
        rw [Real.sin_pi_div_six] at h; linarith
      by_cases hγ : r < π / 2 - beta
      · -- overlapping simplex caps; axis caps clipped, then overlapping
        have h5 := pi_m5_lens h14' (max_lt hγ (by linarith))
        rw [max_eq_left (by linarith)] at h5
        have h8 := pi_m8_lens h12' (max_lt (by linarith) (by linarith))
        have h3 := E3_le (r := r) (by linarith) hγ.le
        have hL := L8_le (ρ := max r (π / 2 - arctan (7/5))) (hr6.trans (le_max_left _ _))
          (max_le hγ.le (by linarith))
        rw [h5, h8]
        simp only [G] at h3 hL ⊢
        linarith
      · have hγ' : π / 2 - beta ≤ r := not_lt.mp hγ
        have h5 := pi_m5_nolens h14' (by linarith) (by linarith)
        by_cases h4 : r < π / 4
        · -- disjoint simplex caps, overlapping axis caps; the `1/100` term starts above `cutoff`
          have h8 := pi_m8_lens h12' (max_lt h4 (by linarith))
          rw [max_eq_left (by linarith)] at h8
          have hform : (5 * (-(3 * π / 2) + 5 * r + 5 * (sin r * cos r))
              + G (3 * π) (-16) (-16) 24 r) / 6 - (27/5) * (r - sin r * cos r)
              = G (-(3 * π / 4)) (-39/10) (69/10) 4 r := by
            simp only [G]; ring
          rw [h5, h8]
          by_cases hc : cutoff < r
          · rw [if_pos hc]
            have hmono := G_le_right (a := -(3 * π / 4)) (b := -39/10) (c := 69/10) (d := 4)
              (r0 := r) (r1 := π / 4)
              (fun x hx => E6_deriv_nonneg (by linarith [hx.1]) hx.2.le) (left_mem_Icc.mpr h4.le)
            have hq := E6_quarter
            linarith
          · rw [if_neg hc]
            have hmono := G_le_right (a := -(3 * π / 4)) (b := -39/10) (c := 69/10) (d := 4)
              (r0 := r) (r1 := cutoff)
              (fun x hx => E6_deriv_nonneg (by linarith [hx.1]) (by linarith [hx.2]))
              (left_mem_Icc.mpr (not_lt.mp hc))
            have hq := E6_cutoff
            linarith
        · -- both frames with disjoint caps, up to and including `r = π/2`
          have h4' : π / 4 ≤ r := not_lt.mp h4
          have h8 := pi_m8_nolens h12' (by linarith) (by linarith)
          rw [h5, h8, if_pos (by linarith)]
          have hl := last_piece h4' hr2
          linarith

/-- Inequality (1) of docs/frame-mixture.md for every radius `0 < r < π/2`. -/
theorem scalar_budget : ScalarBudget := by
  intro r hr
  refine (scalar_budget_closed ⟨hr.1.le, hr.2.le⟩).trans ?_
  have hle : (if cutoff < r then (1/100:ℝ) else 0) ≤ (if cutoff ≤ r then (1/100:ℝ) else 0) := by
    by_cases h : cutoff < r
    · rw [if_pos h, if_pos h.le]
    · rw [if_neg h]; split_ifs <;> norm_num
  linarith

end
end CapBody.TwoFrames
