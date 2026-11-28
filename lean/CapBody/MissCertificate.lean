import CapBody.AngleBounds

/-! The miss upper bounds and cap-area lower bounds in the original 73 rows.
We clear the positive π denominator. The clipped radius and the lens branch are checked, not guessed. -/
namespace CapBody.Cert
open Real

def betaB : Band := ⟨0.91173829096840,0.91173829096857⟩
def tangentB : Band := ⟨1.29099444873580,1.29099444873582⟩
private theorem beta_data : betaB.Holds beta ∧ tangentB.Holds (tan beta) := by
  have hn : 0 ≤ beta := by dsimp [beta]; positivity [arccos_nonneg (-(1:ℝ)/4)]
  have hr : beta ≤ π/2 := by dsimp [beta]; linarith [arccos_le_pi (-(1:ℝ)/4)]
  have hc := cos_nonneg_of_mem_Icc (show beta ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hr⟩)
  have hsq : cos beta^2 = 3/8 := by
    have h : cos (2*beta) = -(1:ℝ)/4 := by
      rw [show 2*beta = arccos (-(1:ℝ)/4) by unfold beta; ring]; exact cos_arccos (by norm_num) (by norm_num)
    rw [cos_two_mul] at h; linarith
  let C : Band := ⟨0.61237243569579,0.61237243569580⟩
  have hC : C.Holds (cos beta) := by
    change (0.61237243569579:ℝ) ≤ _ ∧ _ ≤ 0.61237243569580
    constructor <;> nlinarith only [hsq,hc,sq_nonneg (cos beta - 0.61237243569579),sq_nonneg (cos beta - 0.61237243569580)]
  have low : C.hi ≤ (cosine (pt betaB.lo)).lo := by decide +kernel
  have high : (cosine (pt betaB.hi)).hi ≤ C.lo := by decide +kernel
  have a : (betaB.lo:ℝ) ∈ Set.Icc 0 (π/2) := by norm_num [betaB]; linarith [pi_gt_three]
  have b : (betaB.hi:ℝ) ∈ Set.Icc 0 (π/2) := by norm_num [betaB]; linarith [pi_gt_three]
  have hbeta : betaB.Holds beta := ⟨(strictAntiOn_cos.le_iff_ge ⟨hn,hr.trans (by linarith [pi_pos])⟩
    ⟨a.1,a.2.trans (by linarith [pi_pos])⟩).mp (known_le hC (cos_mem (pt_mem _) a.2) low),
    (strictAntiOn_cos.le_iff_ge ⟨b.1,b.2.trans (by linarith [pi_pos])⟩ ⟨hn,hr.trans (by linarith [pi_pos])⟩).mp
      (known_le (cos_mem (pt_mem _) b.2) hC high)⟩
  have htan : (tan beta)^2 = 5/3 := by
    rw [tan_eq_sin_div_cos,div_pow,hsq,sin_sq,hsq]; norm_num
  have ht := tan_nonneg_of_nonneg_of_le_pi_div_two hn hr
  refine ⟨hbeta,?_⟩
  change (1.29099444873580:ℝ) ≤ _ ∧ _ ≤ 1.29099444873582
  constructor <;> nlinarith only [htan,ht,sq_nonneg (tan beta-1.29099444873580),sq_nonneg (tan beta-1.29099444873582)]

def capNum (y : Band) := y - pt (1/2) * sine (pt 2*y)
theorem capNum_mem {a : Band} {y : ℝ} (ha : a.Holds y) (hy : 0 ≤ y) :
    (capNum a).Holds (y - sin y*cos y) := by
  have he := ha.sub ((pt_mem (1/2)).mul (sin_mem 16 ((pt_mem 2).mul ha) (by norm_num; positivity)))
  unfold capNum; convert he using 1; push_cast; rw [sin_two_mul]; ring

private def areaOK (r : Row) := decide ((pt (cost r.area)*piB).hi ≤ (capNum (tickB r.lo)).lo)
private theorem area_sound (r : Row) (h : areaOK r = true) : scaled r.area ≤ area4 (tick r.lo) := by
  rw [area4,le_div_iff₀ pi_pos,← cost_eq]
  exact known_le ((pt_mem _).mul pi_mem) (capNum_mem (tick_mem _) (by unfold tick; positivity)) (of_decide_eq_true h)

def baseNum (a : Band) := piB - pt 5 * capNum a
def lensNum (a : Band) := capNum a - betaB + cosine a * cosine a * tangentB
private def psiQ : ℚ := 120127138942692/100000000000000
private def missOK (r : Row) : Bool := if r.hi = 5760 then decide (scale ≤ r.miss) else
  let y := half-tickB r.hi; let pay := pt (cost r.miss)*piB
  decide (0 ≤ y.lo ∧ y.hi ≤ psiQ ∧ (baseNum y).hi ≤ pay.lo ∧
    (y.hi ≤ betaB.lo ∨ (baseNum y + pt 10*lensNum y).hi ≤ pay.lo))

private theorem miss_sound (r : Row) (h : missOK r = true) : upper4 (tick r.hi) ≤ scaled r.miss := by
  by_cases he : r.hi = 5760
  · have hpay : scale ≤ r.miss := of_decide_eq_true (by simpa [missOK,he] using h)
    have ht : tick r.hi = π/2 := by rw [he]; unfold tick; norm_num; ring
    have hb : (0:ℝ) ≤ beta := by unfold beta; positivity [arccos_nonneg (-(1:ℝ)/4)]
    have : (1:ℝ) ≤ scaled r.miss := (one_le_div (by norm_num [scale] : (0:ℝ) < scale)).mpr (by exact_mod_cast hpay)
    simpa [upper4,ht,psi,min_eq_left (by norm_num : (0:ℝ) ≤ 120127138942692/100000000000000),area4,lens4,hb] using this
  let y := π/2-tick r.hi; let a := half-tickB r.hi; let pay := pt (cost r.miss)*piB
  have ha : a.Holds y := half_mem.sub (tick_mem _)
  have hpay : pay.Holds (scaled r.miss*π) := by rw [← cost_eq]; exact (pt_mem _).mul pi_mem
  obtain ⟨hz,hclip,hbase,hlens⟩ : 0 ≤ a.lo ∧ a.hi ≤ psiQ ∧ (baseNum a).hi ≤ pay.lo ∧
      (a.hi ≤ betaB.lo ∨ (baseNum a + pt 10*lensNum a).hi ≤ pay.lo) := of_decide_eq_true (by simpa [missOK,he] using h)
  have hy := (show (0:ℝ) ≤ a.lo by exact_mod_cast hz).trans ha.1
  have psi_eq : (psiQ:ℝ) = psi := by norm_num [psiQ,psi]
  have hclip' : y ≤ psi := ha.2.trans (by rw [← psi_eq]; exact_mod_cast hclip)
  have hy' : y ≤ π/2 := sub_le_self _ (by dsimp [tick]; positivity)
  have hN := capNum_mem ha hy
  have hB := pi_mem.sub ((pt_mem 5).mul hN)
  rw [upper4,show min (π/2-tick r.hi) psi = y from min_eq_left hclip']
  by_cases Hb : y ≤ beta
  · rw [lens4,if_pos Hb,area4]; have H := known_le hB hpay hbase
    push_cast at H; field_simp; nlinarith only [H]
  · obtain h | h := hlens
    · exact (Hb (known_le ha beta_data.1 h)).elim
    · have hc := cos_mem ha hy'
      have hL := (hN.sub beta_data.1).add ((hc.mul hc).mul beta_data.2)
      have H := known_le (hB.add ((pt_mem 10).mul hL)) hpay h
      rw [lens4,if_neg Hb,area4]; push_cast at H; field_simp; nlinarith only [H]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem area_column (r : Row) (hr : r ∈ gaugeRows) : scaled r.area ≤ area4 (tick r.lo) := by
  have checked : gaugeRows.all areaOK = true := by decide +kernel
  exact area_sound _ (List.all_eq_true.mp checked _ hr)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem miss_column (r : Row) (hr : r ∈ gaugeRows) : upper4 (tick r.hi) ≤ scaled r.miss := by
  have checked : gaugeRows.all missOK = true := by decide +kernel
  exact miss_sound _ (List.all_eq_true.mp checked _ hr)

end CapBody.Cert
