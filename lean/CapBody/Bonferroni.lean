import CapBody.RandomReduction

/-! Two-term Bonferroni for five possibly dependent events, including all triple intersections. -/
namespace CapBody
open Set MeasureTheory
noncomputable section

def pairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun ij => ij.1 < ij.2)

private def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem mask_count : ∀ b : Fin 5 → Bool,
    (if ∀ i, b i = false then 1 else 0) + ∑ i, bit (b i) ≤
      1 + ∑ ij ∈ pairs, bit (b ij.1 && b ij.2) := by decide

theorem five_bonferroni {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Fin 5 → Set Ω) (hm : ∀ i, MeasurableSet (C i)) {a l : ℝ}
    (ha : ∀ i, a ≤ μ.real (C i)) (hl : ∀ i j : Fin 5, i < j → μ.real (C i ∩ C j) ≤ l) :
    μ.real (⋃ i, C i)ᶜ ≤ 1 - 5*a + 10*l := by
  classical
  let D := (⋃ i, C i)ᶜ
  let L (ij : Fin 5 × Fin 5) := C ij.1 ∩ C ij.2
  let f (s : Set Ω) := s.indicator (1 : Ω → ℝ)
  have md : MeasurableSet D := (MeasurableSet.iUnion hm).compl
  have ml (ij) : MeasurableSet (L ij) := (hm _).inter (hm _)
  have fi {s : Set Ω} (h : MeasurableSet s) : Integrable (f s) μ := (integrable_const _).indicator h
  have pt (z : Ω) : f D z + ∑ i, f (C i) z ≤ 1 + ∑ ij ∈ pairs, f (L ij) z := by
    let b (i : Fin 5) := decide (z ∈ C i)
    have h : ((if ∀ i, b i = false then 1 else 0 : ℕ) : ℝ) + ∑ i, (bit (b i) : ℝ) ≤
        1 + ∑ ij ∈ pairs, (bit (b ij.1 && b ij.2) : ℝ) := by exact_mod_cast mask_count b
    simpa [f,D,L,b,bit,Set.indicator,Set.mem_compl_iff,not_exists] using h
  have hint := integral_mono ((fi md).add (integrable_finsetSum _ fun i _ => fi (hm i)))
    ((integrable_const 1).add (integrable_finsetSum _ fun ij _ => fi (ml ij))) pt
  simp only [Pi.add_apply] at hint
  rw [integral_add (fi md) (integrable_finsetSum Finset.univ fun i _ => fi (hm i)),
    integral_add (integrable_const _) (integrable_finsetSum _ fun ij _ => fi (ml ij)),
    integral_finsetSum _ (fun i _ => fi (hm i)), integral_finsetSum _ (fun ij _ => fi (ml ij))] at hint
  simp only [f,integral_indicator_one md,integral_indicator_one (hm _),integral_indicator_one (ml _),
    integral_const,probReal_univ,one_smul] at hint
  have singles : 5 * a ≤ ∑ i, μ.real (C i) := by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  have doubles : ∑ ij ∈ pairs, μ.real (L ij) ≤ 10*l := by
    have hn : pairs.card = 10 := by decide
    simpa [hn] using Finset.sum_le_sum (s := pairs) (fun ij h => hl ij.1 ij.2 (Finset.mem_filter.mp h).2)
  change μ.real D ≤ _; linarith

#print axioms five_bonferroni
end
end CapBody
