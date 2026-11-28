import CapBody.MissCertificate

/-! An inverse-trig-free lower certificate: the exact weight maximizes a signed cap integral
in its upper limit. Thus *any* rational trial angle in the first quadrant is sound. -/
namespace CapBody.Cert
open Real Set MeasureTheory
noncomputable section

private def primitive (b t : ℝ) := ((t-sin (4*t)/4)/(4*π)-b^2*area4 t)/(1-b^2)

/-- The derivative has the sign of `cos² t - b²`; tangency is an allowed endpoint. -/
theorem trial_le_max {b q : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (hq : q ∈ Icc 0 (π/2)) :
    primitive b q ≤ primitive b (arccos b) := by
  let y := arccos b
  have hy : y ∈ Icc 0 (π/2) := ⟨arccos_nonneg _,arccos_le_pi_div_two.mpr hb⟩
  have he : cos y = b := cos_arccos (by linarith) hb'.le
  have hd : 0 < 1-b^2 := by nlinarith [mul_pos (sub_pos.mpr hb') (show 0 < 1+b by linarith)]
  let f (t : ℝ) := ((2/π)/(1-b^2))*(sin t^2*cos t^2-b^2*sin t^2)
  have hi (a c : ℝ) : IntervalIntegrable f volume a c := (show Continuous f by dsimp [f]; fun_prop).intervalIntegrable a c
  have val (t : ℝ) : ∫ x in 0..t, f x = primitive b t := angularMean _ _
  rw [← val,← val]
  rcases le_total q y with h | h
  · have hA := intervalIntegral.integral_add_adjacent_intervals (hi 0 q) (hi q y)
    have hB : 0 ≤ ∫ t in q..y, f t := intervalIntegral.integral_nonneg h fun t ht => by
      have hc := cos_le_cos_of_nonneg_of_le_pi (hq.1.trans ht.1) (by linarith [hy.2,pi_pos]) ht.2
      rw [he] at hc; dsimp only [f]
      apply mul_nonneg (by positivity); nlinarith only [mul_nonneg (sq_nonneg (sin t)) (sub_nonneg.mpr (pow_le_pow_left₀ hb hc 2))]
    linarith only [hA,hB]
  · have hA := intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi y q)
    have hB : 0 ≤ ∫ t in y..q, -f t := intervalIntegral.integral_nonneg h fun t ht => by
      have hc := cos_le_cos_of_nonneg_of_le_pi hy.1 (by linarith [ht.2,hq.2,pi_pos]) ht.1
      rw [he] at hc
      have h0 := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [hy.1,ht.1,pi_pos],ht.2.trans hq.2⟩)
      dsimp only [f]; apply neg_nonneg.mpr; apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      nlinarith only [mul_nonneg (sq_nonneg (sin t)) (sub_nonneg.mpr (pow_le_pow_left₀ h0 hc 2))]
    rw [intervalIntegral.integral_neg] at hB; linarith only [hA,hB]

end

def invRoot : Band := ⟨0.44721359549995793928,0.44721359549995793929⟩
private theorem inv_mem : invRoot.Holds ((√5:ℝ)⁻¹) := by
  have hsq : ((√5:ℝ)⁻¹)^2 = 1/5 := by rw [inv_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]; norm_num
  have hn : 0 ≤ ((√5:ℝ)⁻¹) := by positivity
  change (0.44721359549995793928:ℝ) ≤ _ ∧ _ ≤ 0.44721359549995793929
  constructor <;> nlinarith only [hsq,hn,sq_nonneg ((√5:ℝ)⁻¹-0.44721359549995793928),sq_nonneg ((√5:ℝ)⁻¹-0.44721359549995793929)]

def cutB (a : Band) := pt 3 * sine a - pt 2 * cosine a
def heightB (a : Band) : Band :=
  let t := (pt 3*cosine a - pt 2*sine a)*invRoot; ⟨max 0 t.lo,max 0 t.hi⟩
private theorem height_data {l : ℝ} {a : Band} (h : a.Holds l) (hl : 0 ≤ l) (hr : l < π/2) :
    (cutB a).Holds (3*sin l-2*cos l) ∧ (heightB a).Holds (height l) ∧
      (arctan (2/3) ≤ l ↔ 0 ≤ 3*sin l-2*cos l) := by
  have hs := sin_mem 16 h hl; have hc := cos_mem h hr.le
  have h₁ := ((pt_mem 3).mul hs).sub ((pt_mem 2).mul hc)
  have h₂ := (((pt_mem 3).mul hc).sub ((pt_mem 2).mul hs)).mul inv_mem
  push_cast at h₁ h₂
  refine ⟨h₁,?_,?_⟩
  · unfold heightB Band.Holds; push_cast; unfold height; rw [div_eq_mul_inv]
    exact ⟨max_le_max le_rfl h₂.1,max_le_max le_rfl h₂.2⟩
  · have H := strictMonoOn_tan.le_iff_le (show arctan (2/3:ℝ) ∈ Ioo (-(π/2)) (π/2) from
        ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩) (show l ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hr⟩)
    have cp := cos_pos_of_mem_Ioo (show l ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hr⟩)
    rw [tan_arctan,tan_eq_sin_div_cos,le_div_iff₀ cp] at H; rw [← H]; constructor <;> intro h <;> linarith

-- These operations only suggest a rational trial angle. Their approximation error is irrelevant:
-- the checker proves the required sign at the actual suggested point. Truncating avoids huge powers.
private def rounded (n : ℕ) (x : ℚ) : ℚ := (⌊x*n⌋:ℤ)/(n:ℚ)
private def trial (b : Band) : ℚ :=
  let t := rounded (10^8) b.hi
  let p := ((List.range 8).map (fun k => ((Nat.choose (2*k) k : ℕ):ℚ)*t^(2*k+1)/(4^k*(2*k+1:ℚ)))).sum
  rounded (10^7) (piB.lo/2-p)

private def residual (b : Band) (q g : ℚ) :=
  let b2 := b*b
  pt q - pt (1/4)*sine (pt (4*q)) - pt 4*b2*capNum (pt q) - pt g*(pt 4*piB)*(pt 1-b2)
private def weightOK (r : Row) : Bool :=
  let a := tickB r.lo; let c := cutB a; let b := heightB a; let q := trial b
  decide (a.hi < half.lo ∧
    ((r.gauge = 0 ∧ c.hi < 0) ∨ (0 ≤ c.lo ∧ b.hi < 1 ∧ 0 ≤ q ∧ q ≤ half.lo ∧ 0 ≤ (residual b q (cost r.gauge)).lo)))

private theorem weight_sound (r : Row) (h : weightOK r = true) : scaled r.gauge ≤ weight4 (tick r.lo) := by
  let l := tick r.lo; let a := tickB r.lo; let c := cutB a; let b := heightB a; let q := trial b
  have ha := tick_mem r.lo
  obtain ⟨hr,hs⟩ : a.hi < half.lo ∧ ((r.gauge = 0 ∧ c.hi < 0) ∨
      (0 ≤ c.lo ∧ b.hi < 1 ∧ 0 ≤ q ∧ q ≤ half.lo ∧ 0 ≤ (residual b q (cost r.gauge)).lo)) := of_decide_eq_true h
  have hl : 0 ≤ l := by dsimp [l,tick]; positivity
  have hl' : l < π/2 := lt_of_le_of_lt ha.2 ((show (a.hi:ℝ) < (half.lo:ℝ) by exact_mod_cast hr).trans_le half_mem.1)
  obtain ⟨hc,hb,hcut⟩ := height_data ha hl hl'
  rcases hs with ⟨hg,hneg⟩ | ⟨hp,hsmall,hq,hq',hres⟩
  · have hn : ¬ arctan (2/3) ≤ l := fun h => (not_le.mpr (hc.2.trans_lt (by exact_mod_cast hneg : (c.hi:ℝ) < 0))) (hcut.mp h)
    change scaled r.gauge ≤ weight4 l; simp [weight4,hn,hg,scaled]
  have hge : arctan (2/3) ≤ l := hcut.mpr ((show (0:ℝ) ≤ c.lo by exact_mod_cast hp).trans hc.1)
  have hr₀ : 0 ≤ height l := le_max_left ..
  have hr₁ : height l < 1 := hb.2.trans_lt (by exact_mod_cast hsmall : (b.hi:ℝ) < 1)
  have hr₂ : 0 < 1-(height l)^2 := by nlinarith [mul_pos (sub_pos.mpr hr₁) (show 0 < 1+height l by linarith)]
  have hq₀ : 0 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq₁ : (q:ℝ) ≤ π/2 := (show (q:ℝ) ≤ (half.lo:ℝ) by exact_mod_cast hq').trans half_mem.1
  have hss := sin_mem 16 (pt_mem (4*q)) (by push_cast; positivity)
  have hbb := hb.mul hb; have hqN := capNum_mem (pt_mem q) hq₀
  have H := (((pt_mem q).sub ((pt_mem (1/4)).mul hss)).sub (((pt_mem 4).mul hbb).mul hqN)).sub
    ((((pt_mem (cost r.gauge)).mul ((pt_mem 4).mul pi_mem))).mul ((pt_mem 1).sub hbb))
  have H' := (show (0:ℝ) ≤ ((residual b q (cost r.gauge)).lo:ℝ) by exact_mod_cast hres).trans H.1
  push_cast at H'; rw [cost_eq] at H'
  change scaled r.gauge ≤ weight4 l; rw [weight4,if_pos hge]
  apply le_trans _ (trial_le_max hr₀ hr₁ ⟨hq₀,hq₁⟩)
  rw [primitive,le_div_iff₀ hr₂,area4]; field_simp; rw [mul_comm (q:ℝ) 4]; dsimp only [l]; nlinarith only [H']

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem weight_column (r : Row) (hr : r ∈ gaugeRows) : scaled r.gauge ≤ weight4 (tick r.lo) := by
  have checked : gaugeRows.all weightOK = true := by decide +kernel
  exact weight_sound _ (List.all_eq_true.mp checked _ hr)

end CapBody.Cert
