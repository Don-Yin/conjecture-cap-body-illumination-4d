import CapBody.TwoFrameGeometry
import CapBody.TwoFrameScalar

/-! The three parts of the frame-mixture proof (docs/frame-mixture.md) put together: the
scalar inequality (1) for all radii (`scalar_budget`, `CapBody/TwoFrameScalar.lean`), the bound
of nine on large caps (`large_cap_law`, `CapBody/LargeCap.lean`) and the geometry of the two
rotated frames (`ten_of_two_frame_bounds`, `CapBody/TwoFrameGeometry.lean`). The shared sphere
modules transitively import the 73-row data, but the proof does not use any of those rows.
`CapBody.TenDirections`, the previous endpoint, is not imported. -/
namespace CapBody.TwoFrames

/-- Ten directions suffice, by the frame-mixture route and with no hypotheses. -/
theorem ten_directions_frame_mixture : TenDirectionTarget :=
  ten_of_two_frame_bounds scalar_budget large_cap_law

#print axioms scalar_budget
#print axioms large_cap_law
#print axioms ten_directions_frame_mixture
end CapBody.TwoFrames
