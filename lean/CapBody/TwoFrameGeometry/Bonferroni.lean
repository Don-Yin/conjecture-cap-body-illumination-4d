import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Two-term Bonferroni for any finite family of possibly dependent events. The pair sum
runs over ordered off-diagonal pairs, so each unordered pair is counted twice. No table,
no enumeration of masks: the pointwise count is `[k = 0] + k ≤ 1 + k(k-1)/2`. -/
namespace CapBody.TwoFrames
open Set MeasureTheory
noncomputable section

/-- If `k` of the events occur, at most `1 + k(k-1)/2` is needed to pay for `[k = 0] + k`. -/
theorem count_bonferroni (k : ℕ) :
    (if k = 0 then (1:ℝ) else 0) + (k:ℝ) ≤ 1 + ((k:ℝ) * (k:ℝ) - (k:ℝ)) / 2 := by
  rcases k with _ | _ | k
  · simp
  · simp
  · have h : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    rw [if_neg (by omega)]; push_cast; nlinarith

/-- Pointwise two-term Bonferroni for indicator functions of a finite family. -/
theorem pointwise_bonferroni {Ω ι : Type*} [Fintype ι] [DecidableEq ι] (C : ι → Set Ω) (z : Ω) :
    (⋃ i, C i)ᶜ.indicator (1 : Ω → ℝ) z + ∑ i, (C i).indicator (1 : Ω → ℝ) z ≤
      1 + (∑ ij ∈ (Finset.univ : Finset ι).offDiag, (C ij.1 ∩ C ij.2).indicator (1 : Ω → ℝ) z) / 2 := by
  classical
  let t : Finset ι := Finset.univ.filter (fun i => z ∈ C i)
  have h₁ : (∑ i, (C i).indicator (1 : Ω → ℝ) z) = (t.card : ℝ) := by
    simp [t, Set.indicator_apply, Finset.sum_boole]
  have h₂ : (∑ ij ∈ (Finset.univ : Finset ι).offDiag, (C ij.1 ∩ C ij.2).indicator (1 : Ω → ℝ) z) =
      (t.card : ℝ) * (t.card : ℝ) - (t.card : ℝ) := by
    have e : ((Finset.univ : Finset ι).offDiag.filter (fun ij => z ∈ C ij.1 ∩ C ij.2)) = t.offDiag := by
      ext ⟨i,j⟩; simp [t, Finset.mem_offDiag]; tauto
    have hc : (t.offDiag.card : ℝ) = (t.card : ℝ) * (t.card : ℝ) - (t.card : ℝ) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    rw [← hc, ← e]
    simp [Set.indicator_apply, Finset.sum_boole]
  have h₀ : (⋃ i, C i)ᶜ.indicator (1 : Ω → ℝ) z = if t.card = 0 then (1:ℝ) else 0 := by
    have hiff : z ∈ (⋃ i, C i)ᶜ ↔ t.card = 0 := by
      simp [t, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    by_cases hz : z ∈ (⋃ i, C i)ᶜ
    · rw [Set.indicator_of_mem hz, if_pos (hiff.mp hz)]; rfl
    · rw [Set.indicator_of_notMem hz, if_neg (fun h => hz (hiff.mpr h))]
  rw [h₀, h₁, h₂]
  exact count_bonferroni t.card

/-- Two-term Bonferroni: the complement of a finite union costs at most
`1 - Σ P(Cᵢ) + ½ Σ_{i ≠ j} P(Cᵢ ∩ Cⱼ)`. -/
theorem bonferroni_offDiag {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : ι → Set Ω) (hm : ∀ i, MeasurableSet (C i)) :
    μ.real (⋃ i, C i)ᶜ ≤ 1 - ∑ i, μ.real (C i) +
      (∑ ij ∈ (Finset.univ : Finset ι).offDiag, μ.real (C ij.1 ∩ C ij.2)) / 2 := by
  classical
  let D := (⋃ i, C i)ᶜ
  let L (ij : ι × ι) := C ij.1 ∩ C ij.2
  let f (s : Set Ω) := s.indicator (1 : Ω → ℝ)
  have md : MeasurableSet D := (MeasurableSet.iUnion hm).compl
  have ml (ij) : MeasurableSet (L ij) := (hm _).inter (hm _)
  have fi {s : Set Ω} (h : MeasurableSet s) : Integrable (f s) μ := (integrable_const _).indicator h
  have pt (z : Ω) : f D z + ∑ i, f (C i) z ≤
      1 + (∑ ij ∈ (Finset.univ : Finset ι).offDiag, f (L ij) z) / 2 := pointwise_bonferroni C z
  have i₁ : Integrable (fun z => ∑ i, f (C i) z) μ := integrable_finsetSum _ fun i _ => fi (hm i)
  have i₂ : Integrable (fun z => ∑ ij ∈ (Finset.univ : Finset ι).offDiag, f (L ij) z) μ :=
    integrable_finsetSum _ fun ij _ => fi (ml ij)
  have hint := integral_mono ((fi md).add i₁) ((integrable_const (1:ℝ)).add (i₂.div_const 2)) pt
  simp only [Pi.add_apply] at hint
  rw [integral_add (fi md) i₁, integral_add (integrable_const _) (i₂.div_const 2), integral_div,
    integral_finsetSum _ (fun i _ => fi (hm i)), integral_finsetSum _ (fun ij _ => fi (ml ij))] at hint
  simp only [f, integral_indicator_one md, integral_indicator_one (hm _), integral_indicator_one (ml _),
    integral_const, probReal_univ, one_smul] at hint
  change μ.real D ≤ _
  linarith

#print axioms bonferroni_offDiag
end
end CapBody.TwoFrames
