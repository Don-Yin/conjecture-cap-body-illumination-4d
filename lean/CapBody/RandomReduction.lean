import CapBody.Simplex
import CapBody.Angular
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Pull a fixed negative apex back through one common random orthogonal map. The five hits
and the different apices are not independent. Add radial directions only for whomever was missed. -/
namespace CapBody
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

abbrev S3 := Metric.sphere (0 : E) 1
abbrev Rotation := E ≃ₗᵢ[ℝ] E

theorem sphere_unit (x : S3) : ‖(x:E)‖ = 1 := by simp

def opposite (p : E) (hp : 1 < ‖p‖) : S3 := ⟨-center p, by simp [center_unit hp]⟩

def back (R : Rotation) (z : S3) : S3 := ⟨R.symm z, by simp⟩

def openCap (v : E) (t : ℝ) : Set S3 := {z | cos t < ⟪v,(z:E)⟫_ℝ}
def closedCap (v : E) (t : ℝ) : Set S3 := {z | cos t ≤ ⟪v,(z:E)⟫_ℝ}

def missedRegion (r : ℝ) : Set S3 := (⋃ i, openCap (simplex i) (π/2-r))ᶜ

theorem meas_openCap (v : E) (t : ℝ) : MeasurableSet (openCap v t) :=
  (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem meas_closedCap (v : E) (t : ℝ) : MeasurableSet (closedCap v t) :=
  (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

theorem meas_missed (r : ℝ) : MeasurableSet (missedRegion r) :=
  (MeasurableSet.iUnion fun _ => meas_openCap ..).compl

def Miss (R : Rotation) (p : E) : Prop := ∀ i : Fin 5, ¬ApexHit p (R (simplex i))

private theorem transport (R : Rotation) (v z : E) : ⟪z,R v⟫_ℝ = ⟪v,R.symm z⟫_ℝ := by
  rw [← R.inner_map_map v (R.symm z), R.apply_symm_apply, real_inner_comm]

theorem miss_iff (R : Rotation) {p : E} (hp : 1 < ‖p‖) :
    Miss R p ↔ back R (opposite p hp) ∈ missedRegion (radius p) := by
  simp only [Miss, missedRegion, Set.mem_compl_iff, Set.mem_iUnion, not_exists, openCap, Set.mem_ofPred_eq,
    apexHit_iff_open hp, back, opposite, center, radius]
  exact forall_congr' fun i => by rw [transport R (simplex i)]

/-- At the exact covering threshold the physical apex points *towards* a simplex vertex;
the negative test direction points towards its antipodal facet centre. -/
theorem threshold_miss {p : E} (hp : 1 < ‖p‖) (R : Rotation) (he : cos (π/2-radius p) = 1/4) :
    Miss R p ↔ ∃ i, center p = R (simplex i) := by
  rw [miss_iff R hp]
  simp only [missedRegion,mem_compl_iff,mem_iUnion,not_exists,openCap,mem_ofPred_eq,he,not_lt]
  rw [equality_sites (sphere_unit _)]
  apply exists_congr; intro i
  change R.symm (-center p) = -simplex i ↔ center p = R (simplex i)
  simp only [map_neg,neg_inj]
  exact R.toEquiv.symm_apply_eq

/-- Orientations with an apex exactly on a boundary are counted as misses unless another hit is strict. -/
theorem small_no_miss (R : Rotation) {p : E} (hp : 1 < ‖p‖) (hs : radius p ≤ 896*π/11520) : ¬ Miss R p := by
  rw [miss_iff R hp]
  obtain ⟨i,hi⟩ := simplex_cover (sphere_unit (back R (opposite p hp)))
  simpa [missedRegion] using (show ∃ i, back R (opposite p hp) ∈ openCap (simplex i) (π/2-radius p) from
    ⟨i,(small_strict hp hs).trans_le hi⟩)

private theorem inward (R : Rotation) {x : E} (hx : ‖x‖ = 1) : ∃ i, ⟪x,R (simplex i)⟫_ℝ < 0 := by
  obtain ⟨i,hi⟩ := simplex_cover (z := R.symm (-x)) (by simp [hx])
  rw [← transport, inner_neg_left] at hi
  exact ⟨i,by linarith⟩

/-- Fill the ten slots by repetition after constructing a nonempty set of at most ten directions. -/
private theorem pad_ten {d : Finset E} (hd : d.Nonempty) (hc : d.card ≤ 10) :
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

private def misses (R : Rotation) (s : Finset E) : Finset E := by
  classical exact s.filter (Miss R)

/-- Proposition 4 + the floor step of (6), now constructing actual rays on all frontier points. -/
theorem patch_rotation {s : Finset E} (R : Rotation) (hp : ∀ p ∈ s, 1 < ‖p‖)
    (hc : Convex ℝ (body s)) (hmiss : (misses R s).card ≤ 5) :
    ∃ v : Fin 10 → E, (∀ i, ‖v i‖ = 1) ∧ ∀ x ∈ frontier (body s), ∃ i, Illuminates (body s) x (v i) := by
  classical
  let ds := Finset.univ.image (fun i => R (simplex i))
  let extras := (misses R s).image (fun p => -center p)
  let dirs := ds ∪ extras
  have hds (i : Fin 5) : R (simplex i) ∈ dirs := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hcard : dirs.card ≤ 10 := calc
    _ ≤ ds.card + extras.card := Finset.card_union_le ..
    _ ≤ 5 + (misses R s).card := Nat.add_le_add (by simpa [ds] using (Finset.card_image_le (s := Finset.univ) (f := fun i => R (simplex i)))) Finset.card_image_le
    _ ≤ 10 := by omega
  have hunit : ∀ v ∈ dirs, ‖v‖ = 1 := by
    intro v hv; rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; simp [simplex_unit]
    · obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp h; simp [center_unit (hp p (Finset.mem_filter.mp hp').1)]
  have hl := illuminate_body hc hp hunit (fun x hx => by
    obtain ⟨i,hi⟩ := inward R hx; exact ⟨_,hds i,hi⟩) (fun p hp' => by
      by_cases hm : Miss R p
      · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp',hm⟩)),(radial_patch (hp p hp')).2⟩
      · obtain ⟨i,hi⟩ : ∃ i, ApexHit p (R (simplex i)) := by simpa [Miss] using hm
        exact ⟨_,hds i,hi⟩)
  obtain ⟨v,hv,hs⟩ := pad_ten ⟨_,hds 0⟩ hcard
  refine ⟨v,fun i => hunit _ (hv i),fun x hx => ?_⟩
  obtain ⟨w,hw,hi⟩ := hl x hx
  obtain ⟨i,rfl⟩ := hs w hw; exact ⟨i,hi⟩

/-- Under the explicit inverse-orbit law, the sum of the true one-apex miss probabilities is
sufficient. No independence hypothesis. -/
theorem ten_of_regions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : Measure S3) (R : Ω → Rotation) (law : ∀ z, MeasurePreserving (fun w => back (R w) z) μ σ)
    {s : Finset E} (hp : ∀ p ∈ s, 1 < ‖p‖) (hc : Convex ℝ (body s))
    (budget : ∑ p ∈ s, σ.real (missedRegion (radius p)) ≤ 299/50) :
    ∃ v : Fin 10 → E, (∀ i, ‖v i‖ = 1) ∧ ∀ x ∈ frontier (body s), ∃ i, Illuminates (body s) x (v i) := by
  classical
  let B (p : E) : Set Ω := {w | Miss (R w) p}
  have pre (p) (h : 1 < ‖p‖) : B p = (fun w => back (R w) (opposite p h)) ⁻¹' missedRegion (radius p) :=
    Set.ext fun w => miss_iff (R w) h
  have mb (p) (h : p ∈ s) : MeasurableSet (B p) := by
    rw [pre _ (hp _ h)]; exact (law _).measurable (meas_missed _)
  let f (p : E) := (B p).indicator (fun _ => (1:ℝ))
  have hi (p) (h : p ∈ s) : Integrable (f p) μ := (integrable_const _).indicator (mb p h)
  have eq (w : Ω) : ((misses (R w) s).card : ℝ) = ∑ p ∈ s, f p w := by
    simp [f,B,Set.indicator,misses,Finset.sum_boole]
  have hint : Integrable (fun w => ((misses (R w) s).card : ℝ)) μ := by
    simp_rw [eq]; exact integrable_finsetSum _ hi
  have hm : ∫ w, ((misses (R w) s).card : ℝ) ∂μ ≤ 299/50 := by
    simp_rw [eq]; rw [integral_finsetSum _ hi]
    apply le_trans _ budget
    apply Finset.sum_le_sum; intro p h
    change ∫ a, (B p).indicator (1 : Ω → ℝ) a ∂μ ≤ _
    rw [integral_indicator_one (mb p h), measureReal_def, pre _ (hp _ h),
      (law _).measure_preimage (meas_missed _).nullMeasurableSet]; rfl
  obtain ⟨w,hw⟩ := existsAtMostFive μ _ hint hm
  exact patch_rotation (R w) hp hc hw

#print axioms threshold_miss
#print axioms patch_rotation
#print axioms ten_of_regions
end
end CapBody
