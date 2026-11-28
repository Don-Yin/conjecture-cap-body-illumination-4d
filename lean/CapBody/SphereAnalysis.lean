import CapBody.Bridge
import CapBody.Bonferroni

/-! Explicit analytic input and its consequences for strict and closed caps. -/
namespace CapBody
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

def area4 (t : ℝ) := (t-sin t*cos t)/π
def beta := arccos (-(1:ℝ)/4)/2
def psi := (120127138942692 : ℝ)/100000000000000

def lens4 (t : ℝ) := if t ≤ beta then 0 else
  (t - beta - cos t * sin t + (cos t)^2 * tan beta)/π

def upper4 (u : ℝ) := let y := min (π/2-u) psi; 1-5*area4 y + 10*lens4 y

def weight4 (l : ℝ) := if arctan (2/3) ≤ l then
  let b := height l; let y := arccos b
  ((y-sin (4*y)/4)/(4*π)-b^2*area4 y)/(1-b^2) else 0

/-- S³ polar-coordinate identity; the test function depends only on the indicated projection. -/
def PolarLaw (σ : Measure S3) : Prop := ∀ v : E, ‖v‖ = 1 → ∀ t ∈ Icc 0 π, ∀ f : ℝ → ℝ, Continuous f →
  ∫ z in closedCap v t, f ⟪v,(z:E)⟫_ℝ ∂σ = ∫ a in 0..t, (2/π)*sin a^2*f (cos a)

/-- The nonempty-interior branch of Lemma 5 specialized to dimension four and this simplex. -/
def LensLaw (σ : Measure S3) : Prop := ∀ i j : Fin 5, i < j → ∀ t ∈ Ioc beta (π/2),
  σ.real (closedCap (simplex i) t ∩ closedCap (simplex j) t) = lens4 t

theorem closed_area (σ : Measure S3) (h : PolarLaw σ) {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 π) :
    σ.real (closedCap v t) = area4 t := by
  have he := h v hv t ht (fun _ => 1) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one,intervalIntegral.integral_const_mul,integral_sin_sq,
    sin_zero,zero_mul,zero_sub,sub_zero] at he
  rw [he]; unfold area4; ring

/-- Opposite closed cap is the complement of the open cap, including at t=0 and t=π. -/
theorem open_area (σ : Measure S3) [IsProbabilityMeasure σ] (h : PolarLaw σ) {v : E} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 π) : σ.real (openCap v t) = area4 t := by
  have he : openCap v t = (closedCap (-v) (π-t))ᶜ := by
    ext z; simp [openCap,closedCap,cos_pi_sub]
  rw [he,measureReal_compl (meas_closedCap ..),probReal_univ,closed_area σ h (by simpa using hv)
    ⟨by linarith [ht.2],by linarith [ht.1]⟩]
  simp only [area4,sin_pi_sub,cos_pi_sub]; field_simp; ring

private theorem open_sub_closed (v : E) (t : ℝ) : openCap v t ⊆ closedCap v t :=
  fun z hz => (show cos t < ⟪v,(z:E)⟫_ℝ from hz).le

theorem cap_boundary_null (σ : Measure S3) [IsProbabilityMeasure σ] (h : PolarLaw σ)
    {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 π) : σ.real (closedCap v t \ openCap v t) = 0 := by
  rw [measureReal_sdiff (open_sub_closed v t) (meas_openCap ..),closed_area σ h hv ht,open_area σ h hv ht,sub_self]

/-- Covers by closed caps are open covers only modulo null sets at the threshold. -/
theorem cutoff_null (σ : Measure S3) [IsProbabilityMeasure σ] (h : PolarLaw σ) {r : ℝ}
    (hr : π/2-r ∈ Icc 0 π) (hc : cos (π/2-r) ≤ 1/4) : σ.real (missedRegion r) = 0 := by
  let B (i : Fin 5) := closedCap (simplex i) (π/2-r) \ openCap (simplex i) (π/2-r)
  have sub : missedRegion r ⊆ ⋃ i, B i := by
    intro z hz; obtain ⟨i,hi⟩ := simplex_cover (sphere_unit z)
    exact mem_iUnion.mpr ⟨i,hc.trans hi,fun o => hz (mem_iUnion.mpr ⟨i,o⟩)⟩
  have hb (i : Fin 5) : σ.real (B i) = 0 := cap_boundary_null σ h (simplex_unit _) hr
  have hu := (measureReal_mono (μ := σ) sub).trans (measureReal_iUnion_fintype_le B)
  exact le_antisymm (by simpa only [hb,Finset.sum_const_zero] using hu) (by positivity)

private theorem height_range {l : ℝ} (hl : arctan (2/3) ≤ l) (hr : l < π/2) : height l ∈ Icc 0 1 := by
  have h0 : 0 ≤ arctan (2/3:ℝ) := arctan_nonneg.mpr (by norm_num)
  have hc := cos_pos_of_mem_Ioo (show l ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hr⟩)
  have h := strictMonoOn_tan.monotoneOn ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩ ⟨by linarith [pi_pos],hr⟩ hl
  rw [tan_arctan,tan_eq_sin_div_cos,le_div_iff₀ hc] at h
  refine ⟨le_max_left ..,max_le (by norm_num) ((div_le_one (by positivity)).mpr ?_)⟩
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (2:ℝ)^2 < 5),cos_le_one l]

theorem mean_weight (σ : Measure S3) (h : PolarLaw σ) {v : E} (hv : ‖v‖ = 1) {l : ℝ} (hr : l < π/2) :
    weight σ v l = weight4 l := by
  unfold weight weight4; split_ifs with hl
  · let b := height l
    let y := arccos b
    have hb := height_range hl hr
    have hy : y ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
    have hcos : cos y = b := cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans hb.1) hb.2
    let F (m : ℝ) := (m^2-b^2)/(1-b^2)
    have fe : (fun z : S3 => score b ⟪v,(z:E)⟫_ℝ) = (closedCap v y).indicator (fun z => F ⟪v,(z:E)⟫_ℝ) := by
      funext z
      by_cases hm : b < ⟪v,(z:E)⟫_ℝ
      · simp [score,hm,F,Set.indicator,closedCap,hcos,hm.le]
      · rcases (le_of_not_gt hm).lt_or_eq with lt | eq
        · simp [score,hm,Set.indicator,closedCap,hcos,not_le.mpr lt]
        · simp [score,Set.indicator,closedCap,hcos,eq,F]
    change ∫ z : S3, score b ⟪v,(z:E)⟫_ℝ ∂σ = _
    rw [fe,integral_indicator (meas_closedCap ..), h v hv y hy F (by dsimp [F]; fun_prop)]
    convert angularMean b y using 1
    · apply intervalIntegral.integral_congr; intro x _; dsimp [F]; ring
    · rfl
  · rfl

/-- For the tangency branch only *open* caps are required to be disjoint. -/
theorem simplex_disjoint {i j : Fin 5} (hn : i ≠ j) {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ beta) :
    Disjoint (openCap (simplex i) t) (openCap (simplex j) t) := by
  have hbr : beta ≤ π/2 := by dsimp [beta]; linarith [arccos_le_pi (-(1:ℝ)/4)]
  have hbc : 0 ≤ cos beta := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hbr⟩
  have ha : cos (2*beta) = -(1:ℝ)/4 := by
    rw [show 2*beta = arccos (-(1:ℝ)/4) by dsimp [beta]; ring]
    exact cos_arccos (by norm_num) (by norm_num)
  rw [cos_two_mul] at ha
  have hnorm : ‖simplex i + simplex j‖ = 2*cos beta := by
    have e := norm_add_sq_real (simplex i) (simplex j)
    rw [simplex_unit,simplex_unit,simplex_gram,if_neg hn] at e
    nlinarith [norm_nonneg (simplex i + simplex j)]
  apply Set.disjoint_left.mpr; intro z hz hz'
  have hi : cos t < ⟪simplex i,(z:E)⟫_ℝ := hz
  have hj : cos t < ⟪simplex j,(z:E)⟫_ℝ := hz'
  have hh := real_inner_le_norm (simplex i + simplex j) (z:E)
  rw [inner_add_left,sphere_unit,mul_one,hnorm] at hh
  linarith [cos_le_cos_of_nonneg_of_le_pi ht (by linarith [pi_pos]) hb]

/-- Lemma 6: clip before applying Bonferroni, and bound the true union by inclusion. -/
theorem miss_upper (σ : Measure S3) [IsProbabilityMeasure σ] (polar : PolarLaw σ) (lens : LensLaw σ)
    {u : ℝ} (hu : u ∈ Icc 0 (π/2)) : σ.real (missedRegion u) ≤ upper4 u := by
  let y := min (π/2-u) psi
  have hy : 0 ≤ y := le_min (by linarith [hu.2]) (by unfold psi; norm_num)
  have hle : y ≤ π/2-u := min_le_left ..
  have hy' : y ≤ π/2 := by linarith [hu.1]
  let C (i : Fin 5) := openCap (simplex i) y
  have hs : missedRegion u ⊆ (⋃ i, C i)ᶜ := by
    intro z hz hc; obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    have ha := cos_le_cos_of_nonneg_of_le_pi hy (by linarith [hu.1,pi_pos]) hle
    exact hz (mem_iUnion.mpr ⟨i,ha.trans_lt hi⟩)
  apply (measureReal_mono (μ := σ) hs).trans
  apply five_bonferroni σ C (fun i => meas_openCap ..) (fun i => (open_area σ polar (simplex_unit i) ⟨hy,by linarith [pi_pos]⟩).ge)
  intro i j hij
  by_cases hb : y ≤ beta
  · rw [show C i ∩ C j = ∅ from (simplex_disjoint (ne_of_lt hij) hy hb).inter_eq,lens4,if_pos hb]; simp
  · apply (measureReal_mono (μ := σ) (Set.inter_subset_inter (open_sub_closed (simplex i) y) (open_sub_closed (simplex j) y))).trans
    exact (lens i j hij y ⟨lt_of_not_ge hb,hy'⟩).le

#print axioms cap_boundary_null
#print axioms cutoff_null
#print axioms mean_weight
#print axioms miss_upper
end
end CapBody
