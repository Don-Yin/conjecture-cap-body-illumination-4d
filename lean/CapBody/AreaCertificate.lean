import CapBody.MissCertificate

/-! The area and miss certificates share the same cap-area enclosure. This declaration
preserves the area-column theorem under its original name and import path. -/
namespace CapBody

theorem area_column (r : Row) (hr : r ∈ gaugeRows) : scaled r.area ≤ area4 (tick r.lo) :=
  Cert.area_column r hr

end CapBody
