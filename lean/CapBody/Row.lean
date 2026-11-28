/-! A rational LP column. Area and packing costs are rounded down, misses up. -/
namespace CapBody

structure Row where
  lo : Nat
  hi : Nat
  miss : Nat
  area : Nat
  gauge : Nat
  deriving DecidableEq, Repr

def scale : Nat := 100000000

def columnOK (u v d : Nat) (r : Row) : Bool := decide (d * r.miss ≤ u * r.area + v * r.gauge)

/-- The rows cover exactly the specified mesh interval, without gaps or zero-width bins. -/
def tiles (endpt : Nat) (start : Nat) : List Row → Bool
  | [] => start == endpt
  | r :: rs => start == r.lo && r.lo < r.hi && tiles endpt r.hi rs

end CapBody
