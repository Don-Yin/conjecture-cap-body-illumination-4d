import CapBody.TwoFrameGeometry.Bonferroni
import CapBody.TwoFrameGeometry.PairLens

/-! The miss bound of the specification for any finite frame of unit vectors in which every
ordered pair of distinct members is either antipodal or separated by the common angle `2b`.
Below the covering threshold the miss region is empty, by a *strict* test; from the threshold
on, including equality, the clipped two-term inclusion–exclusion bound is used. -/
namespace CapBody.TwoFrames
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- Unit targets lying in none of the open hit caps of radius `π/2 - r` about the frame. -/
def frameMissed {ι : Type*} (F : ι → E) (r : ℝ) : Set S3 := (⋃ i, openCap (F i) (π/2 - r))ᶜ

theorem meas_frameMissed {ι : Type*} [Countable ι] (F : ι → E) (r : ℝ) :
    MeasurableSet (frameMissed F r) := (MeasurableSet.iUnion fun _ => meas_openCap ..).compl

/-- Unit vectors; the ordered pairs listed in `P` are at angle `2b`, all other ordered pairs
of distinct members are antipodal. -/
structure PairData {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → E) (b : ℝ)
    (P : Finset (ι × ι)) : Prop where
  unit : ∀ i, ‖F i‖ = 1
  sub : P ⊆ (Finset.univ : Finset ι).offDiag
  anti : ∀ ij ∈ (Finset.univ : Finset ι).offDiag \ P, F ij.2 = -F ij.1
  sep : ∀ ij ∈ P, ⟪F ij.1, F ij.2⟫_ℝ = cos (2*b)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-term inclusion–exclusion for equal open caps of radius `y ≤ π/2` about the frame.
`P.card` counts ordered pairs, hence the factor one half. -/
theorem clipped_union_bound (σ : Measure S3) [IsProbabilityMeasure σ] (polar : PolarLaw σ)
    (disk : DiskProjectionLaw σ) {F : ι → E} {b : ℝ} {P : Finset (ι × ι)} (hF : PairData F b P)
    (hb : 0 < b) (hb' : b < π/2) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π/2) :
    σ.real (⋃ i, openCap (F i) y)ᶜ ≤
      1 - (Fintype.card ι : ℝ) * area4 y + ((P.card : ℝ)/2) * pairLens b y := by
  let C (i : ι) := openCap (F i) y
  have hB := bonferroni_offDiag σ C (fun i => meas_openCap ..)
  have singles : ∑ i, σ.real (C i) = (Fintype.card ι : ℝ) * area4 y := by
    rw [Finset.sum_congr rfl (fun i _ => open_area σ polar (hF.unit i) ⟨hy,by linarith [pi_pos]⟩),
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hanti : ∑ ij ∈ (Finset.univ : Finset ι).offDiag \ P, σ.real (C ij.1 ∩ C ij.2) = 0 := by
    apply Finset.sum_eq_zero; intro ij hij
    have he : C ij.1 ∩ C ij.2 = ∅ := by
      change openCap (F ij.1) y ∩ openCap (F ij.2) y = ∅
      rw [hF.anti ij hij]; exact (antipodal_disjoint (F ij.1) hy hy').inter_eq
    rw [he]; simp
  have hsep : ∑ ij ∈ P, σ.real (C ij.1 ∩ C ij.2) ≤ ∑ _ij ∈ P, pairLens b y := by
    apply Finset.sum_le_sum; intro ij hij
    by_cases hyb : y ≤ b
    · have he : C ij.1 ∩ C ij.2 = ∅ :=
        (pair_disjoint (hF.unit _) (hF.unit _) hb.le hb'.le (hF.sep ij hij) hy hyb).inter_eq
      rw [he,pairLens,if_pos hyb]; simp
    · rw [← pair_lens_law disk (hF.unit _) (hF.unit _) hb hb' (hF.sep ij hij) ⟨lt_of_not_ge hyb,hy'⟩]
      exact measureReal_mono (Set.inter_subset_inter (fun z hz => (show cos y < _ from hz).le)
        (fun z hz => (show cos y < _ from hz).le))
  have pairs : ∑ ij ∈ (Finset.univ : Finset ι).offDiag, σ.real (C ij.1 ∩ C ij.2) ≤
      (P.card : ℝ) * pairLens b y := by
    rw [← Finset.sum_sdiff hF.sub,hanti,zero_add]
    simpa [Finset.sum_const,nsmul_eq_mul] using hsep
  change σ.real (⋃ i, C i)ᶜ ≤ _
  linarith

/-- The frame's true miss probability is at most `missBound` of the specification, where `n`
counts the frame, `p` its unordered non-antipodal pairs and `threshold` is a closed covering
height: every unit target has inner product at least `threshold` with some frame member. -/
theorem frame_miss_le (σ : Measure S3) [IsProbabilityMeasure σ] (polar : PolarLaw σ)
    (disk : DiskProjectionLaw σ) {F : ι → E} {b : ℝ} {P : Finset (ι × ι)} (hF : PairData F b P)
    (hb : 0 < b) (hb' : b < π/2) {n p : ℕ} (hn : Fintype.card ι = n) (hp : P.card = 2*p)
    {clip threshold : ℝ} (hclip : 0 ≤ clip)
    (hcover : ∀ z : E, ‖z‖ = 1 → ∃ i, threshold ≤ ⟪F i,z⟫_ℝ) {r : ℝ} (hr : r ∈ Icc 0 (π/2)) :
    σ.real (frameMissed F r) ≤ missBound n p b clip threshold r := by
  unfold missBound
  split_ifs with h
  · have he : frameMissed F r = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => by
      obtain ⟨i,hi⟩ := hcover z (sphere_unit z)
      refine hz (mem_iUnion.mpr ⟨i,?_⟩)
      change cos (π/2 - r) < ⟪F i,(z:E)⟫_ℝ
      rw [cos_pi_div_two_sub]; exact h.trans_le hi
    simp [he]
  · let y := min (π/2-r) clip
    have hy : 0 ≤ y := le_min (by linarith [hr.2]) hclip
    have hle : y ≤ π/2-r := min_le_left ..
    have hy' : y ≤ π/2 := by linarith [hr.1]
    have hs : frameMissed F r ⊆ (⋃ i, openCap (F i) y)ᶜ := by
      intro z hz hc; obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      have ha := cos_le_cos_of_nonneg_of_le_pi hy (by linarith [hr.1,pi_pos]) hle
      exact hz (mem_iUnion.mpr ⟨i,ha.trans_lt hi⟩)
    have hu := clipped_union_bound σ polar disk hF hb hb' hy hy'
    rw [hn,hp] at hu
    refine (measureReal_mono (μ := σ) hs).trans (hu.trans (le_of_eq ?_))
    change _ = 1 - (n:ℝ) * area4 y + (p:ℝ) * pairLens b y
    push_cast; ring

#print axioms clipped_union_bound
#print axioms frame_miss_le
end
end CapBody.TwoFrames
