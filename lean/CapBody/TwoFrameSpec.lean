import CapBody.SphereAnalysis

/-! Interfaces for the separate table-free argument, in the notation of docs/frame-mixture.md. -/
namespace CapBody.TwoFrames
open Real Set
open scoped InnerProductSpace
noncomputable section

def cutoff : ℝ := arccos (1/8 : ℝ) / 2

def pairLens (b y : ℝ) : ℝ := if y ≤ b then 0 else
  (y - b - cos y * sin y + (cos y)^2 * tan b) / π

def missBound (n p : ℕ) (b clip threshold r : ℝ) : ℝ :=
  if sin r < threshold then 0 else
    let y := min (π/2-r) clip
    1 - (n : ℝ) * area4 y + (p : ℝ) * pairLens b y

def m5 (r : ℝ) : ℝ := missBound 5 10 beta (arctan (5/2 : ℝ)) (1/4) r
def m8 (r : ℝ) : ℝ := missBound 8 24 (π/4) (arctan (7/5 : ℝ)) (1/2) r

def ScalarBudget : Prop := ∀ r : ℝ, r ∈ Ioo 0 (π/2) →
  (5*m5 r + m8 r)/6 ≤ (27/5)*area4 r + (if cutoff ≤ r then 1/100 else 0)

def LargeCapLaw : Prop := ∀ (s : Finset E) (x : E → E), (∀ i ∈ s, ‖x i‖ = 1) →
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 1/8) → s.card ≤ 9

end
end CapBody.TwoFrames
