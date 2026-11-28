import CapBody.DiskProjection
import CapBody.LensIntegral

/-! Bisector coordinates of two simplex vertices, and their two closed planar cuts. -/
namespace CapBody
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- Two closed halfplanes at signed angles `±b` from the first axis, with height `c`. -/
def lensCuts (b c : ℝ) : Set (ℝ × ℝ) :=
  {p | c ≤ cos b * p.1 + sin b * p.2 ∧ c ≤ cos b * p.1 - sin b * p.2}

theorem measurableSet_lensCuts (b c : ℝ) : MeasurableSet (lensCuts b c) :=
  (measurableSet_le (measurable_const (a := c))
    (show Measurable (fun p : ℝ × ℝ => cos b * p.1 + sin b * p.2) by fun_prop)).inter
  (measurableSet_le (measurable_const (a := c))
    (show Measurable (fun p : ℝ × ℝ => cos b * p.1 - sin b * p.2) by fun_prop))

theorem lens_beta_range : 0 < beta ∧ beta < π / 2 := by
  unfold beta
  exact ⟨by linarith [arccos_pos.mpr (by norm_num : -(1:ℝ)/4 < 1)],
    by linarith [arccos_lt_pi.mpr (by norm_num : -1 < -(1:ℝ)/4)]⟩

/-- Normalize the sum and difference, not the coordinate axes of the ambient space. -/
theorem exists_lens_axes {i j : Fin 5} (hij : i ≠ j) :
    ∃ v w : E, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v,w⟫_ℝ = 0 ∧
      ∀ t, planeCoords v w ⁻¹' lensCuts beta (cos t) =
        closedCap (simplex i) t ∩ closedCap (simplex j) t := by
  have hb := lens_beta_range
  have hc := cos_pos_of_mem_Ioo (show beta ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos,hb.1],hb.2⟩)
  have hs := sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,pi_pos])
  have ha : cos (2*beta) = -(1:ℝ)/4 := by
    rw [show 2*beta = arccos (-(1:ℝ)/4) by unfold beta; ring]
    exact cos_arccos (by norm_num) (by norm_num)
  rw [cos_two_mul] at ha
  have hg := simplex_gram i j
  rw [if_neg hij] at hg
  have hsum : ‖simplex i + simplex j‖ = 2*cos beta := by
    have h := norm_add_sq_real (simplex i) (simplex j)
    rw [simplex_unit,simplex_unit,hg] at h
    nlinarith [norm_nonneg (simplex i + simplex j)]
  have hsub : ‖simplex i - simplex j‖ = 2*sin beta := by
    have h := norm_sub_sq_real (simplex i) (simplex j)
    rw [simplex_unit,simplex_unit,hg] at h
    nlinarith [sin_sq_add_cos_sq beta,norm_nonneg (simplex i - simplex j)]
  refine ⟨(2*cos beta)⁻¹ • (simplex i + simplex j),
    (2*sin beta)⁻¹ • (simplex i - simplex j), ?_, ?_, ?_, ?_⟩
  · rw [norm_smul_of_nonneg (by positivity),hsum]; field_simp
  · rw [norm_smul_of_nonneg (by positivity),hsub]; field_simp
  · simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_right,inner_add_left,
      real_inner_self_eq_norm_sq,simplex_unit,real_inner_comm (simplex j) (simplex i)]; ring
  · intro t; ext z
    change (_ ≤ cos beta * _ + sin beta * _ ∧ _ ≤ cos beta * _ - sin beta * _) ↔
      (_ ≤ ⟪simplex i,(z:E)⟫_ℝ ∧ _ ≤ ⟪simplex j,(z:E)⟫_ℝ)
    simp only [planeCoords,real_inner_smul_left,inner_add_left,inner_sub_left]
    have cancel (a : ℝ) (h : a ≠ 0) (x : ℝ) : a * ((2*a)⁻¹ * x) = x/2 := by field_simp
    rw [cancel _ hc.ne',cancel _ hs.ne']; constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

/-- The two-cap probability is exactly the closed planar-cut probability under the disk law. -/
theorem capPair_real_eq_diskCuts {σ : Measure S3} (h : DiskProjectionLaw σ)
    {i j : Fin 5} (hij : i ≠ j) (t : ℝ) :
    σ.real (closedCap (simplex i) t ∩ closedCap (simplex j) t) =
      diskMeasure.real (lensCuts beta (cos t)) := by
  obtain ⟨v,w,hv,hw,hvw,he⟩ := exists_lens_axes hij
  have hm : Measurable (planeCoords v w) := by unfold planeCoords; fun_prop
  rw [← h v w hv hw hvw]; simp only [Measure.real,Measure.map_apply hm (measurableSet_lensCuts ..),he]

#print axioms capPair_real_eq_diskCuts
end
end CapBody
