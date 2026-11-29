import CapBody.TwoFrameGeometry.Frames

/-! One common random orthogonal map for a whole frame, for any finite frame. A tip counts as
missed unless some rotated frame direction hits the open ball *strictly*; every missed tip
receives its own inward radial direction. The mean number missed is the sum of the one-tip
miss probabilities, with no independence between tips. Averaging over the choice of frame
(simplex with weight 5/6, signed axes with weight 1/6) then yields one frame and one
orientation that use at most ten directions in total. -/
namespace CapBody.TwoFrames
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- No rotated frame direction enters the open ball from the apex `p`; tangency is a miss. -/
def FrameMiss {ι : Type*} (F : ι → E) (R : Rotation) (p : E) : Prop := ∀ i, ¬ApexHit p (R (F i))

theorem inner_rotate (R : Rotation) (v z : E) : ⟪z,R v⟫_ℝ = ⟪v,R.symm z⟫_ℝ := by
  rw [← R.inner_map_map v (R.symm z),R.apply_symm_apply,real_inner_comm]

/-- The tip is missed exactly when its pulled-back negative centre avoids all open hit caps. -/
theorem frameMiss_iff {ι : Type*} (F : ι → E) (R : Rotation) {p : E} (hp : 1 < ‖p‖) :
    FrameMiss F R p ↔ back R (opposite p hp) ∈ frameMissed F (radius p) := by
  simp only [FrameMiss,frameMissed,Set.mem_compl_iff,Set.mem_iUnion,not_exists,openCap,
    Set.mem_ofPred_eq,apexHit_iff_open hp,back,opposite,center,radius]
  exact forall_congr' fun i => by rw [inner_rotate R (F i)]

open Classical in
/-- The tips of the list that the rotated frame misses. -/
def frameMisses {ι : Type*} (F : ι → E) (R : Rotation) (s : Finset E) : Finset E :=
  s.filter (FrameMiss F R)

theorem mem_frameMisses {ι : Type*} {F : ι → E} {R : Rotation} {s : Finset E} {p : E} :
    p ∈ frameMisses F R s ↔ p ∈ s ∧ FrameMiss F R p := by
  classical exact Finset.mem_filter

/-- The mean number of missed tips is the sum of the one-tip miss probabilities. -/
theorem expected_frameMisses {ι : Type*} [Countable ι] (F : ι → E) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : Measure S3) (R : Ω → Rotation)
    (law : ∀ z, MeasurePreserving (fun w => back (R w) z) μ σ) {s : Finset E}
    (hp : ∀ p ∈ s, 1 < ‖p‖) :
    Integrable (fun w => ((frameMisses F (R w) s).card : ℝ)) μ ∧
      ∫ w, ((frameMisses F (R w) s).card : ℝ) ∂μ = ∑ p ∈ s, σ.real (frameMissed F (radius p)) := by
  classical
  let B (p : E) : Set Ω := {w | FrameMiss F (R w) p}
  have pre (p) (h : 1 < ‖p‖) :
      B p = (fun w => back (R w) (opposite p h)) ⁻¹' frameMissed F (radius p) :=
    Set.ext fun w => frameMiss_iff F (R w) h
  have mb (p) (h : p ∈ s) : MeasurableSet (B p) := by
    rw [pre _ (hp _ h)]; exact (law _).measurable (meas_frameMissed _ _)
  let f (p : E) := (B p).indicator (fun _ => (1:ℝ))
  have hi (p) (h : p ∈ s) : Integrable (f p) μ := (integrable_const _).indicator (mb p h)
  have eq (w : Ω) : ((frameMisses F (R w) s).card : ℝ) = ∑ p ∈ s, f p w := by
    simp [f,B,Set.indicator,frameMisses,Finset.sum_boole]
  refine ⟨by simp_rw [eq]; exact integrable_finsetSum _ hi,?_⟩
  simp_rw [eq]; rw [integral_finsetSum _ hi]
  apply Finset.sum_congr rfl; intro p h
  change ∫ a, (B p).indicator (1 : Ω → ℝ) a ∂μ = _
  rw [integral_indicator_one (mb p h),measureReal_def,pre _ (hp _ h),
    (law _).measure_preimage (meas_frameMissed _ _).nullMeasurableSet]; rfl

/-- Fill ten slots by repetition from a nonempty set of at most ten directions. -/
theorem pad_ten {d : Finset E} (hd : d.Nonempty) (hc : d.card ≤ 10) :
    ∃ v : Fin 10 → E, (∀ i, v i ∈ d) ∧ ∀ x ∈ d, ∃ i, v i = x := by
  classical
  obtain ⟨x,hx⟩ := hd
  let e := d.equivFin
  let v (i : Fin 10) : E := if h : (i:ℕ) < d.card then (e.symm ⟨i,h⟩).val else x
  refine ⟨v,fun i => ?_,fun y hy => ?_⟩
  · dsimp [v]; split <;> first | exact Subtype.property _ | exact hx
  · let j := e ⟨y,hy⟩
    refine ⟨⟨j,j.isLt.trans_le hc⟩,?_⟩
    simp only [v,dif_pos j.isLt]; exact congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)

/-- Patching for any frame that covers the sphere at a positive height: the rotated frame
gives an inward ray at every point of the unit sphere and strictly hits every tip it does
not miss; each missed tip gets its inward radial direction. -/
theorem patch_frame {ι : Type*} [Fintype ι] (F : ι → E) (hF : ∀ i, ‖F i‖ = 1) {threshold : ℝ}
    (hth : 0 < threshold) (hcover : ∀ z : E, ‖z‖ = 1 → ∃ i, threshold ≤ ⟪F i,z⟫_ℝ)
    {s : Finset E} (R : Rotation) (hp : ∀ p ∈ s, 1 < ‖p‖) (hc : Convex ℝ (body s))
    (hcount : Fintype.card ι + (frameMisses F R s).card ≤ 10) :
    ∃ v : Fin 10 → E, (∀ i, ‖v i‖ = 1) ∧
      ∀ x ∈ frontier (body s), ∃ i, Illuminates (body s) x (v i) := by
  classical
  let ds := Finset.univ.image (fun i => R (F i))
  let extras := (frameMisses F R s).image (fun p => -center p)
  let dirs := ds ∪ extras
  have hds (i : ι) : R (F i) ∈ dirs :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hcard : dirs.card ≤ 10 := calc
    _ ≤ ds.card + extras.card := Finset.card_union_le ..
    _ ≤ Fintype.card ι + (frameMisses F R s).card :=
      Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ) Finset.card_image_le
    _ ≤ 10 := hcount
  have hunit : ∀ v ∈ dirs, ‖v‖ = 1 := by
    intro v hv; rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; simp [hF]
    · obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp h
      simp [center_unit (hp p (mem_frameMisses.mp hp').1)]
  have inward (x : E) (hx : ‖x‖ = 1) : ∃ i, ⟪x,R (F i)⟫_ℝ < 0 := by
    obtain ⟨i,hi⟩ := hcover (R.symm (-x)) (by simp [hx])
    rw [← inner_rotate,inner_neg_left] at hi
    exact ⟨i,by linarith⟩
  have hl := illuminate_body hc hp hunit (fun x hx => by
    obtain ⟨i,hi⟩ := inward x hx; exact ⟨_,hds i,hi⟩) (fun p hp' => by
      by_cases hm : FrameMiss F R p
      · exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_frameMisses.mpr ⟨hp',hm⟩)),
          (radial_patch (hp p hp')).2⟩
      · obtain ⟨i,hi⟩ : ∃ i, ApexHit p (R (F i)) := by simpa [FrameMiss] using hm
        exact ⟨_,hds i,hi⟩)
  obtain ⟨i₀,_⟩ := inward (EuclideanSpace.single 0 1) (by simp)
  obtain ⟨v,hv,hs⟩ := pad_ten ⟨_,hds i₀⟩ hcard
  refine ⟨v,fun i => hunit _ (hv i),fun x hx => ?_⟩
  obtain ⟨w,hw,hi⟩ := hl x hx
  obtain ⟨i,rfl⟩ := hs w hw; exact ⟨i,hi⟩

/-- Averaging over the frame as well as over its orientation. The hypothesis is the expected
total number of directions when the simplex (five initial lights) is used with probability
`5/6` and the signed axes (eight initial lights) with probability `1/6`. If it is below
eleven, one of the two frames in one orientation needs at most ten directions. -/
theorem ten_of_frame_mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : Measure S3) (R : Ω → Rotation) (law : ∀ z, MeasurePreserving (fun w => back (R w) z) μ σ)
    {s : Finset E} (hp : ∀ p ∈ s, 1 < ‖p‖) (hc : Convex ℝ (body s))
    (mixture : (5/6 : ℝ) * (5 + ∑ p ∈ s, σ.real (frameMissed simplex (radius p))) +
      (1/6) * (8 + ∑ p ∈ s, σ.real (frameMissed axes (radius p))) < 11) :
    ∃ v : Fin 10 → E, (∀ i, ‖v i‖ = 1) ∧
      ∀ x ∈ frontier (body s), ∃ i, Illuminates (body s) x (v i) := by
  by_contra hcon
  have h5 (w : Ω) : 6 ≤ (frameMisses simplex (R w) s).card := by
    by_contra h
    exact hcon (patch_frame simplex simplex_unit (by norm_num : (0:ℝ) < 1/4)
      (fun _ hz => simplex_cover hz) (R w) hp hc (by rw [Fintype.card_fin]; omega))
  have h8 (w : Ω) : 3 ≤ (frameMisses axes (R w) s).card := by
    by_contra h
    exact hcon (patch_frame axes axes_unit (by norm_num : (0:ℝ) < 1/2)
      (fun _ hz => axes_cover hz) (R w) hp hc
      (by rw [show Fintype.card (Fin 4 × Bool) = 8 by simp]; omega))
  obtain ⟨i5,e5⟩ := expected_frameMisses simplex μ σ R law hp
  obtain ⟨i8,e8⟩ := expected_frameMisses axes μ σ R law hp
  have b5 : (6:ℝ) ≤ ∫ w, ((frameMisses simplex (R w) s).card : ℝ) ∂μ := calc
    (6:ℝ) = ∫ _, (6:ℝ) ∂μ := by simp
    _ ≤ _ := integral_mono (integrable_const _) i5 fun w => by
      change (6:ℝ) ≤ ((frameMisses simplex (R w) s).card : ℝ); exact_mod_cast h5 w
  have b8 : (3:ℝ) ≤ ∫ w, ((frameMisses axes (R w) s).card : ℝ) ∂μ := calc
    (3:ℝ) = ∫ _, (3:ℝ) ∂μ := by simp
    _ ≤ _ := integral_mono (integrable_const _) i8 fun w => by
      change (3:ℝ) ≤ ((frameMisses axes (R w) s).card : ℝ); exact_mod_cast h8 w
  rw [e5] at b5; rw [e8] at b8
  linarith

#print axioms expected_frameMisses
#print axioms patch_frame
#print axioms ten_of_frame_mixture
end
end CapBody.TwoFrames
