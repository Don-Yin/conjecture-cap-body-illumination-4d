import CapBody.RandomReduction
import CapBody.Dual
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The interface between the 73 literal columns and normalized cap-body geometry.
The three one-sided bounds of `SphericalRows` concern a *single* bin at a time. -/
namespace CapBody
open Set Real MeasureTheory
open scoped InnerProductSpace
noncomputable section

def tick (n : ℕ) : ℝ := n * π / 11520
def scaled (n : ℕ) : ℝ := n / (scale : ℝ)
def weight (σ : Measure S3) (v : E) (l : ℝ) : ℝ := if arctan (2/3) ≤ l then
  ∫ z : S3, score (height l) ⟪v,(z:E)⟫_ℝ ∂σ else 0

structure SphericalRows (σ : Measure S3) : Prop where
  miss : ∀ row ∈ gaugeRows, σ.real (missedRegion (tick row.hi)) ≤ scaled row.miss
  area : ∀ row ∈ gaugeRows, ∀ v : E, ‖v‖ = 1 → scaled row.area ≤ σ.real (closedCap v (tick row.lo))
  gauge : ∀ row ∈ gaugeRows, ∀ v : E, ‖v‖ = 1 → scaled row.gauge ≤ weight σ v (tick row.lo)

theorem tick_mono : Monotone tick := fun _ _ h => by unfold tick; gcongr

theorem locate {rs : List Row} {a b : ℕ} {x : ℝ} (ht : tiles b a rs = true) (ha : tick a < x)
    (hb : x ≤ tick b) : ∃ row ∈ rs, tick row.lo < x ∧ x ≤ tick row.hi := by
  induction rs generalizing a with
  | nil => simp [tiles] at ht; subst b; linarith
  | cons r rs ih =>
    simp only [tiles,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
    obtain ⟨⟨rfl,_⟩,hrest⟩ := ht
    by_cases h : x ≤ tick r.hi
    · exact ⟨r,List.mem_cons_self,ha,h⟩
    · obtain ⟨r',hm,hx⟩ := ih hrest (lt_of_not_ge h)
      exact ⟨r',List.mem_cons_of_mem _ hm,hx⟩

theorem miss_mono {r u : ℝ} (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ π/2) : missedRegion r ⊆ missedRegion u := by
  intro z hz hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  apply hz (mem_iUnion.mpr ⟨i,?_⟩)
  have he : cos (π/2-r) ≤ cos (π/2-u) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  exact he.trans_lt hi

private theorem score_integrable (σ : Measure S3) [IsProbabilityMeasure σ] (v : E) (b : ℝ) :
    Integrable (fun z : S3 => score b ⟪v,(z:E)⟫_ℝ) σ := by
  have he (m : ℝ) : score b m = ((max b m)^2-b^2)/(1-b^2) := by
    by_cases h : b < m
    · simp [score,h,max_eq_right h.le]
    · simp [score,h,max_eq_left (le_of_not_gt h)]
  simp_rw [he]
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

private theorem weight_budget (σ : Measure S3) [IsProbabilityMeasure σ] {t : Finset E} (l : E → ℝ)
    (hp : ∀ p ∈ t, 1 < ‖p‖) (hl : ∀ p ∈ t, 0 ≤ l p ∧ l p < radius p)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    ∑ p ∈ t, weight σ (center p) (l p) ≤ 1 := by
  classical
  let f := t.filter fun p => arctan (2/3) ≤ l p
  have sub : f ⊆ t := Finset.filter_subset ..
  simpa only [f,Finset.sum_filter,weight] using
    (separatedMean σ f center (fun z : S3 => (z:E)) l sphere_unit
      (fun p h => center_unit (hp _ (sub h)))
      (fun p h => ⟨(Finset.mem_filter.mp h).2,((hl _ (sub h)).2.trans (radius_range (hp p (sub h))).2)⟩)
      (fun p h q h' hn => (center_separation (hp _ (sub h)) (hp _ (sub h')) (hd _ (sub h) _ (sub h') hn)).trans
        (cos_le_cos_of_nonneg_of_le_pi (add_nonneg (hl _ (sub h)).1 (hl _ (sub h')).1)
          (by linarith [(radius_range (hp p (sub h))).2,(radius_range (hp q (sub h'))).2])
          (add_le_add (hl _ (sub h)).2.le (hl _ (sub h')).2.le)))
      (fun p _ => score_integrable σ _ _))

private theorem area_budget (σ : Measure S3) [IsProbabilityMeasure σ] {t : Finset E} (l : E → ℝ)
    (hp : ∀ p ∈ t, 1 < ‖p‖) (hl : ∀ p ∈ t, 0 ≤ l p ∧ l p < radius p)
    (hd : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → Disjoint (visible p) (visible q)) :
    ∑ p ∈ t, σ.real (closedCap (center p) (l p)) ≤ 1 := by
  let C (p : E) := closedCap (center p) (l p)
  have hdis : (t : Set E).PairwiseDisjoint C := by
    intro p h q h' hn; apply Set.disjoint_left.mpr; intro z hz hz'
    exact Set.disjoint_left.mp (hd _ h _ h' hn)
      (visible_of_closed (hp _ h) (sphere_unit z) (hl _ h).1 (hl _ h).2 hz)
      (visible_of_closed (hp _ h') (sphere_unit z) (hl _ h').1 (hl _ h').2 hz')
  change ∑ p ∈ t, σ.real (C p) ≤ 1
  rw [← measureReal_biUnion_finset hdis (fun _ _ => meas_closedCap ..)]
  simp

set_option maxRecDepth 8192 in
private theorem price {row : Row} (hr : row ∈ gaugeRows) :
    scaled row.miss ≤ (24/5)*scaled row.area + (59/50)*scaled row.gauge := by
  have all : gaugeRows.all (columnOK 240 59 50) = true := by decide
  have h : 50 * row.miss ≤ 240 * row.area + 59 * row.gauge := by simpa [columnOK] using List.all_eq_true.mp all row hr
  have h' : (50:ℝ)*row.miss ≤ 240*row.area + 59*row.gauge := by exact_mod_cast h
  unfold scaled scale; norm_num; linarith

/-- The same tiling witness used by `locate` certifies every endpoint and positive width. -/
private theorem tiles_bounds {rs : List Row} {a b : ℕ} (h : tiles b a rs = true) :
    a ≤ b ∧ ∀ row ∈ rs, a ≤ row.lo ∧ row.lo < row.hi ∧ row.hi ≤ b := by
  induction rs generalizing a with
  | nil => simpa [tiles] using (show a = b from by simpa [tiles] using h).le
  | cons r rs ih =>
    simp only [tiles, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hw⟩, ht⟩ := h
    obtain ⟨he, hr⟩ := ih ht
    refine ⟨hw.le.trans he, fun row hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨le_rfl, hw, he⟩
    · obtain ⟨hl, hb⟩ := hr row hm
      exact ⟨hw.le.trans hl, hb⟩

theorem tick_last : tick 5760 = π/2 := by unfold tick; norm_num; ring

theorem row_range {r : Row} (h : r ∈ gaugeRows) :
    (0 ≤ tick r.lo ∧ tick r.lo < π/2) ∧ tick r.hi ∈ Icc 0 (π/2) := by
  obtain ⟨_, hw, he⟩ := (tiles_bounds meshCoverage.2).2 r h
  have hlt : (r.lo : ℝ) < 5760 := by exact_mod_cast hw.trans_le he
  exact ⟨⟨by dsimp [tick]; positivity, by dsimp [tick]; nlinarith [mul_lt_mul_of_pos_right hlt pi_pos]⟩,
    by dsimp [tick]; positivity, tick_last ▸ tick_mono he⟩

/-- All geometric budgets, row assignment, and dual summation are tied to the *same* apex list. -/
theorem region_budget (σ : Measure S3) [IsProbabilityMeasure σ] (rows : SphericalRows σ)
    {s : Finset E} (hp : ∀ p ∈ s, 1 < ‖p‖) (hd : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (visible p) (visible q)) :
    ∑ p ∈ s, σ.real (missedRegion (radius p)) ≤ 299/50 := by
  classical
  let t := s.filter (fun p => tick 896 < radius p)
  have ht : t ⊆ s := Finset.filter_subset ..
  have skip (p) (hs : p ∈ s) (hn : p ∉ t) : σ.real (missedRegion (radius p)) = 0 := by
    have hsmall : radius p ≤ tick 896 := by simpa [t,hs] using hn
    have he : missedRegion (radius p) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z h => by
      obtain ⟨i,hi⟩ := simplex_cover (sphere_unit z)
      exact h (mem_iUnion.mpr ⟨i,(small_strict (hp _ hs) hsmall).trans_le hi⟩)
    simp [he]
  rw [← Finset.sum_subset ht (fun i hi hn => skip i hi hn)]
  have hrow (p) (h : p ∈ t) : ∃ r ∈ gaugeRows, tick r.lo < radius p ∧ radius p ≤ tick r.hi := by
    apply locate meshCoverage.2 (Finset.mem_filter.mp h).2
    rw [tick_last]; exact (radius_range (hp _ (ht h))).2.le
  let r (p : E) : Row := if h : p ∈ t then (hrow p h).choose else ⟨0,0,0,0,0⟩
  have H (p) (h : p ∈ t) : r p ∈ gaugeRows ∧ tick (r p).lo < radius p ∧ radius p ≤ tick (r p).hi := by
    simpa [r,h] using (hrow p h).choose_spec
  let l (p : E) := tick (r p).lo
  have h₁ (p) (h : p ∈ t) : 0 ≤ l p ∧ l p < radius p := ⟨by dsimp [l,tick]; positivity,(H p h).2.1⟩
  have hd' := fun p (h : p ∈ t) q (h' : q ∈ t) => hd p (ht h) q (ht h')
  have hp' := fun p (h : p ∈ t) => hp p (ht h)
  have ha := area_budget σ l hp' h₁ hd'
  have hg := weight_budget σ l hp' h₁ hd'
  have per (p) (h : p ∈ t) : σ.real (missedRegion (radius p)) ≤
      (24/5)*σ.real (closedCap (center p) (l p))+(59/50)*weight σ (center p) (l p) := by
    obtain ⟨hr,_,hu⟩ := H p h
    have hz := center_unit (hp' p h)
    have hsmall := measureReal_mono (μ := σ) (miss_mono (radius_range (hp' p h)).1.le hu (row_range hr).2.2)
    exact (hsmall.trans (rows.miss _ hr)).trans ((price hr).trans <|
      add_le_add (mul_le_mul_of_nonneg_left (rows.area _ hr _ hz) (by norm_num))
        (mul_le_mul_of_nonneg_left (rows.gauge _ hr _ hz) (by norm_num)))
  have ht' := Finset.sum_le_sum per
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht'
  linarith

/-- Conditional target, from binwise spherical data and the uniform inverse-rotation marginal.
Neither is an axiom. No condition on a particular cap body or its histogram remains. -/
theorem ten_of_spherical_rows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (σ : Measure S3) [IsProbabilityMeasure σ] (R : Ω → Rotation)
    (law : ∀ z, MeasurePreserving (fun w => back (R w) z) μ σ) (rows : SphericalRows σ) : TenDirectionTarget := by
  intro K hK
  obtain ⟨s,hp,eq,hd⟩ := normalized_presentation hK
  have hc : Convex ℝ (body s) := eq ▸ hK.1
  rw [eq]; exact ten_of_regions μ σ R law hp hc (region_budget σ rows hp hd)

#print axioms region_budget
#print axioms ten_of_spherical_rows
end
end CapBody
