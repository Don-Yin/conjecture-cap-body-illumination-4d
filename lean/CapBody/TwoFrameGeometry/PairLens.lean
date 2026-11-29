import CapBody.TwoFrameSpec
import CapBody.LensFromDisk

/-! Two caps of equal radius about any two unit vectors at angle `2b`, not just two simplex
vertices. Antipodal caps and caps of radius at most `b` have disjoint interiors; above `b` the
closed intersection has exactly the area `pairLens b` of the specification. The only analytic
inputs are the planar projection law, the planar cut area and the evaluated lens integral. -/
namespace CapBody.TwoFrames
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- Normalized sum and difference of two unit vectors at angle `2b`, with `0 < b < π/2`. -/
theorem exists_pair_axes {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {b : ℝ} (hb : 0 < b) (hb' : b < π/2)
    (huv : ⟪u,v⟫_ℝ = cos (2*b)) :
    ∃ a w : E, ‖a‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪a,w⟫_ℝ = 0 ∧
      ∀ t, planeCoords a w ⁻¹' lensCuts b (cos t) = closedCap u t ∩ closedCap v t := by
  have hc := cos_pos_of_mem_Ioo (show b ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hb'⟩)
  have hs := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])
  rw [cos_two_mul] at huv
  have hsum : ‖u + v‖ = 2*cos b := by
    have h := norm_add_sq_real u v
    rw [hu,hv,huv] at h
    nlinarith [norm_nonneg (u + v)]
  have hsub : ‖u - v‖ = 2*sin b := by
    have h := norm_sub_sq_real u v
    rw [hu,hv,huv] at h
    nlinarith [sin_sq_add_cos_sq b,norm_nonneg (u - v)]
  refine ⟨(2*cos b)⁻¹ • (u + v), (2*sin b)⁻¹ • (u - v), ?_, ?_, ?_, ?_⟩
  · rw [norm_smul_of_nonneg (by positivity),hsum]; field_simp
  · rw [norm_smul_of_nonneg (by positivity),hsub]; field_simp
  · simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_right,inner_add_left,
      real_inner_self_eq_norm_sq,hu,hv,real_inner_comm v u]; ring
  · intro t; ext z
    change (_ ≤ cos b * _ + sin b * _ ∧ _ ≤ cos b * _ - sin b * _) ↔
      (_ ≤ ⟪u,(z:E)⟫_ℝ ∧ _ ≤ ⟪v,(z:E)⟫_ℝ)
    simp only [planeCoords,real_inner_smul_left,inner_add_left,inner_sub_left]
    have cancel (a : ℝ) (h : a ≠ 0) (x : ℝ) : a * ((2*a)⁻¹ * x) = x/2 := by field_simp
    rw [cancel _ hc.ne',cancel _ hs.ne']; constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

/-- Nonempty-interior branch: the closed two-cap intersection has area `pairLens b t`. -/
theorem pair_lens_law {σ : Measure S3} (disk : DiskProjectionLaw σ) {u v : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) {b : ℝ} (hb : 0 < b) (hb' : b < π/2) (huv : ⟪u,v⟫_ℝ = cos (2*b))
    {t : ℝ} (ht : t ∈ Ioc b (π/2)) :
    σ.real (closedCap u t ∩ closedCap v t) = pairLens b t := by
  obtain ⟨a,w,ha,hw,haw,he⟩ := exists_pair_axes hu hv hb hb' huv
  have hm : Measurable (planeCoords a w) := by unfold planeCoords; fun_prop
  have h₁ : σ.real (closedCap u t ∩ closedCap v t) = diskMeasure.real (lensCuts b (cos t)) := by
    rw [← disk a w ha hw haw]; simp only [Measure.real,Measure.map_apply hm (measurableSet_lensCuts ..),he]
  rw [h₁,diskMeasure_lensCuts hb hb' (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,hb,ht.1],ht.2⟩)
    (cos_le_cos_of_nonneg_of_le_pi hb.le (by linarith [ht.2,pi_pos]) ht.1.le),
    eval_lens hb ht.1 ht.2,pairLens,if_neg (not_le.mpr ht.1)]

/-- Tangency branch: only the *open* caps are claimed to be disjoint. -/
theorem pair_disjoint {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π/2)
    (huv : ⟪u,v⟫_ℝ = cos (2*b)) {t : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    Disjoint (openCap u t) (openCap v t) := by
  have hbc : 0 ≤ cos b := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hb'⟩
  rw [cos_two_mul] at huv
  have hnorm : ‖u + v‖ = 2*cos b := by
    have e := norm_add_sq_real u v
    rw [hu,hv,huv] at e
    nlinarith [norm_nonneg (u + v)]
  apply Set.disjoint_left.mpr; intro z hz hz'
  have hi : cos t < ⟪u,(z:E)⟫_ℝ := hz
  have hj : cos t < ⟪v,(z:E)⟫_ℝ := hz'
  have hh := real_inner_le_norm (u + v) (z:E)
  rw [inner_add_left,sphere_unit,mul_one,hnorm] at hh
  linarith [cos_le_cos_of_nonneg_of_le_pi ht (by linarith [pi_pos]) htb]

/-- Antipodal open caps of radius at most `π/2` do not overlap. -/
theorem antipodal_disjoint (u : E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    Disjoint (openCap u t) (openCap (-u) t) := by
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],ht'⟩
  apply Set.disjoint_left.mpr; intro z hz hz'
  have hi : cos t < ⟪u,(z:E)⟫_ℝ := hz
  have hj : cos t < ⟪-u,(z:E)⟫_ℝ := hz'
  rw [inner_neg_left] at hj; linarith

#print axioms pair_lens_law
#print axioms pair_disjoint
#print axioms antipodal_disjoint
end
end CapBody.TwoFrames
