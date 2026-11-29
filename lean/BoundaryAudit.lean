import CapBody.TwoFrameAssembly
import CapBody.TwoFrameScalarThresholds
import CapBody.RouteCheck

-- Check the two boundary conventions against their actual scalar functions. This is
-- a statement about an inequality, not about every orientation hitting at equality.
example {r : ℝ} (hr : r ∈ Set.Icc 0 (Real.pi/2)) :
    (5 * CapBody.TwoFrames.m5 r + CapBody.TwoFrames.m8 r) / 6 ≤
      (27/5) * CapBody.area4 r + (if CapBody.TwoFrames.cutoff < r then 1/100 else 0) :=
  CapBody.TwoFrames.scalar_budget_closed hr

#print axioms CapBody.TwoFrames.scalar_budget_any_convention
#print axioms CapBody.TwoFrames.large_cap_law
#print axioms CapBody.TwoFrames.ten_directions_frame_mixture
#check_no_table CapBody.TwoFrames.scalar_budget_any_convention
#check_no_table CapBody.TwoFrames.large_cap_law
#check_no_table CapBody.TwoFrames.ten_directions_frame_mixture
#check_table_control CapBody.ten_of_uniform_rows
