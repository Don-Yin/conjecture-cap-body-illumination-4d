import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Delsarte–Goethals–Seidel bound in dimension four, by explicit tensor Gram identities.

At most nine unit vectors of `ℝ⁴` have all mutual inner products `≤ 1/8`. The certificate is

`(t + 3/4)² (t - 1/8) = 35/128 + (7/8) t + (11/8) (t² - 1/4) + (t³ - t/2)`,

where `t`, `t² - 1/4` and `t³ - t/2` are the inner products of `x`, `x ⊗ x - I/4` and the
trace-corrected cube of `x`. This file imports Mathlib only: no table, no measure, no `CapBody`
module. -/
namespace CapBody.TwoFrames.Delsarte
open scoped InnerProductSpace
noncomputable section

/-- A sum of all entries of a real Gram matrix is a squared norm. -/
theorem gram_sum_nonneg {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Finset ι) (φ : ι → F) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪φ i, φ j⟫_ℝ := by
  have h : ∑ i ∈ s, ∑ j ∈ s, ⟪φ i, φ j⟫_ℝ = ⟪∑ i ∈ s, φ i, ∑ j ∈ s, φ j⟫_ℝ := by
    rw [sum_inner]; exact Finset.sum_congr rfl fun i _ => (inner_sum ..).symm
  rw [h]; exact real_inner_self_nonneg

/-- Degree two: `x ⊗ x - I/4`. -/
def quad (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4 × Fin 4) :=
  WithLp.toLp 2 fun k => x k.1 * x k.2 - if k.1 = k.2 then 1/4 else 0

/-- Degree three: `x ⊗ x ⊗ x` minus one sixth of the three ways to pair two indices. -/
def cubic (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4) :=
  WithLp.toLp 2 fun k => x k.1 * x k.2.1 * x k.2.2 -
    ((if k.2.1 = k.2.2 then x k.1 else 0) + (if k.1 = k.2.2 then x k.2.1 else 0) +
      (if k.1 = k.2.1 then x k.2.2 else 0)) / 6

theorem inner_four (v z : EuclideanSpace ℝ (Fin 4)) :
    ⟪v, z⟫_ℝ = v 0 * z 0 + v 1 * z 1 + v 2 * z 2 + v 3 * z 3 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]; ring

theorem norm_sq_four (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_four]; ring

/-- Valid for all vectors; on the unit sphere it is `t² - 1/4`. -/
theorem inner_quad (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪quad x, quad y⟫_ℝ = ⟪x, y⟫_ℝ ^ 2 - ‖x‖ ^ 2 / 4 - ‖y‖ ^ 2 / 4 + 1 / 4 := by
  rw [inner_four, norm_sq_four, norm_sq_four]
  simp [PiLp.inner_apply, quad, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

/-- Valid for all vectors; on the unit sphere it is `t³ - t/2`. -/
theorem inner_cubic (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪cubic x, cubic y⟫_ℝ =
      ⟪x, y⟫_ℝ ^ 3 - ⟪x, y⟫_ℝ * ‖x‖ ^ 2 / 2 - ⟪x, y⟫_ℝ * ‖y‖ ^ 2 / 2 + ⟪x, y⟫_ℝ / 2 := by
  rw [inner_four, norm_sq_four, norm_sq_four]
  simp [PiLp.inner_apply, cubic, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

theorem inner_quad_unit {x y : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪quad x, quad y⟫_ℝ = ⟪x, y⟫_ℝ ^ 2 - 1 / 4 := by
  rw [inner_quad, hx, hy]; ring

theorem inner_cubic_unit {x y : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪cubic x, cubic y⟫_ℝ = ⟪x, y⟫_ℝ ^ 3 - ⟪x, y⟫_ℝ / 2 := by
  rw [inner_cubic, hx, hy]; ring

/-- The certificate polynomial. It vanishes at `1/8` and is nonpositive below it. -/
def cert (t : ℝ) : ℝ := (t + 3/4) ^ 2 * (t - 1/8)

theorem cert_nonpos {t : ℝ} (ht : t ≤ 1/8) : cert t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)

theorem cert_one : cert 1 = 343/128 := by norm_num [cert]

theorem cert_eighth : cert (1/8) = 0 := by norm_num [cert]

/-- The expansion of the note in `U₀ = 1`, `U₁ = 2t`, `U₂ = 4t² - 1`, `U₃ = 8t³ - 4t`. -/
theorem cert_chebyshev (t : ℝ) :
    cert t = 35/128 * 1 + 7/16 * (2 * t) + 11/32 * (4 * t ^ 2 - 1) + 1/8 * (8 * t ^ 3 - 4 * t) := by
  unfold cert; ring

/-- The expansion in the three Gram kernels, for unit vectors. -/
theorem cert_expand {x y : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    cert ⟪x, y⟫_ℝ =
      35/128 + 7/8 * ⟪x, y⟫_ℝ + 11/8 * ⟪quad x, quad y⟫_ℝ + ⟪cubic x, cubic y⟫_ℝ := by
  rw [inner_quad_unit hx hy, inner_cubic_unit hx hy, cert_chebyshev]; ring

/-- `35 N² ≤ 343 N` for every finite family of unit vectors with mutual inner products `≤ 1/8`.
The index set may be empty, and equality `⟪x i, x j⟫ = 1/8` is allowed. -/
theorem card_sq_le {ι : Type*} (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin 4))
    (hx : ∀ i ∈ s, ‖x i‖ = 1) (hxy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 1/8) :
    35 * (s.card : ℝ) ^ 2 ≤ 343 * (s.card : ℝ) := by
  classical
  have h1 := gram_sum_nonneg s x
  have h2 := gram_sum_nonneg s fun i => quad (x i)
  have h3 := gram_sum_nonneg s fun i => cubic (x i)
  have lower : 35/128 * (s.card : ℝ) ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, cert ⟪x i, x j⟫_ℝ := by
    have e : ∑ i ∈ s, ∑ j ∈ s, cert ⟪x i, x j⟫_ℝ =
        35/128 * (s.card : ℝ) ^ 2 + 7/8 * (∑ i ∈ s, ∑ j ∈ s, ⟪x i, x j⟫_ℝ) +
          11/8 * (∑ i ∈ s, ∑ j ∈ s, ⟪quad (x i), quad (x j)⟫_ℝ) +
          ∑ i ∈ s, ∑ j ∈ s, ⟪cubic (x i), cubic (x j)⟫_ℝ := by
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
        cert_expand (hx i hi) (hx j hj)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e]; linarith
  have upper : ∑ i ∈ s, ∑ j ∈ s, cert ⟪x i, x j⟫_ℝ ≤ 343/128 * (s.card : ℝ) := by
    have row : ∀ i ∈ s, ∑ j ∈ s, cert ⟪x i, x j⟫_ℝ ≤ 343/128 := by
      intro i hi
      rw [← Finset.add_sum_erase s _ hi, real_inner_self_eq_norm_sq, hx i hi, one_pow, cert_one]
      have off : ∑ j ∈ s.erase i, cert ⟪x i, x j⟫_ℝ ≤ 0 := Finset.sum_nonpos fun j hj =>
        cert_nonpos (hxy i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
      linarith
    calc
      _ ≤ ∑ _i ∈ s, (343/128 : ℝ) := Finset.sum_le_sum row
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- At most nine unit vectors of `ℝ⁴` have all mutual inner products `≤ 1/8`. -/
theorem card_le_nine {ι : Type*} (s : Finset ι) (x : ι → EuclideanSpace ℝ (Fin 4))
    (hx : ∀ i ∈ s, ‖x i‖ = 1) (hxy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 1/8) :
    s.card ≤ 9 := by
  have h := card_sq_le s x hx hxy
  by_contra hcon
  have h10 : (10 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hcon)
  nlinarith [mul_nonneg (sub_nonneg.mpr h10) (show (0 : ℝ) ≤ s.card by positivity)]

#print axioms gram_sum_nonneg
#print axioms inner_quad
#print axioms inner_cubic
#print axioms cert_expand
#print axioms card_sq_le
#print axioms card_le_nine
end
end CapBody.TwoFrames.Delsarte
