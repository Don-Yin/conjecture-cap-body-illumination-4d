import CapBody.TenDirections
import CapBody.Obstruction
import CapBody.NineObstruction
import CapBody.Tangent
import CapBody.TwoFrameAssembly
import CapBody.TwoFrameGeometry.Checks
import CapBody.TwoFrameScalarThresholds

/-! Two proofs of `TenDirectionTarget`, neither with hypotheses.

`ten_directions` rotates one simplex and pays for its misses with the 73-row table.
`TenDirections.lean` proves the two spherical integration laws that `ten_from_spherical_laws`
takes as arguments; `all_coefficients` proves the table bounds.

`TwoFrames.ten_directions_frame_mixture` (`TwoFrameAssembly.lean`) chooses between the simplex
and the signed axes, as in docs/frame-mixture.md. Its proof uses neither the table nor
`ten_directions`. `TwoFrameGeometryAudit.lean` and `BoundaryAudit.lean`, next to this file and
outside this library, check that from the proof terms. -/
