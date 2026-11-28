"""Outward-rounded closed forms on the unit sphere in four dimensions."""

from dataclasses import dataclass

from flint import arb

SCALE = 10**8
TICKS = 64  # angular grid points per degree


@dataclass(frozen=True)
class Row:
    """Integer enclosures; multiply real coefficients by SCALE before rounding."""

    lo: int
    hi: int
    miss: int
    area: int
    gauge: int


def lower(x: arb) -> int:
    """Round an Arb enclosure down to a nonnegative scaled lower bound."""
    return max(0, int((x * SCALE).lower().floor().fmpz()))


def upper(x: arb) -> int:
    """Round a probability enclosure up, using the trivial bound of one."""
    return min(SCALE, int((x * SCALE).upper().ceil().fmpz()))


class Sphere:
    """All transcendental constants are constructed at the caller's Arb precision."""

    def __init__(self):
        self.pi = arb.pi()
        self.start = (arb(1) / 4).asin()
        self.beta = (-arb(1) / 4).acos() / 2
        self.psi = arb("1.20127138942692")  # Appendix, maxt_s[4]
        self.cut = (arb(2) / 3).atan()
        if not self.beta < self.psi < (arb(1) / 4).acos():
            raise ValueError(f"invalid psi or ambiguous enclosure: {self.psi}")
        if not self.tick(14 * TICKS) < self.start:
            raise ValueError(f"first enhanced bin starts above covering cutoff {self.start}")

    def tick(self, i: int) -> arb:
        """Convert an integer number of 1/64 degrees to radians."""
        return self.pi * i / (180 * TICKS)

    def area(self, x: arb) -> arb:
        """Normalized measure of a cap on S³, A(x)."""
        return (x - x.sin() * x.cos()) / self.pi

    def miss(self, x: arb) -> arb:
        """Lemma 6 upper bound for the probability of missing one cap."""
        y = (self.pi / 2 - x).min(self.psi)
        base = 1 - 5 * self.area(y)
        if y <= self.beta:
            return base
        if not y > self.beta:
            raise ArithmeticError(f"ambiguous lens branch at base radius {x}")
        c = y.cos()
        lens = (y - self.beta - c * y.sin() + c * c * self.beta.tan()) / self.pi
        return base + 10 * lens

    def gauge(self, x: arb) -> arb:
        """Mean pointwise packing weight for a cap of (lower endpoint) radius x."""
        if not x >= self.cut:
            return arb(0)  # safe even if the test is interval-ambiguous
        h = ((3 * x.cos() - 2 * x.sin()) / arb(5).sqrt()).max(arb(0))
        if not h < 1:
            raise ArithmeticError(f"packing denominator not certified positive: radius={x}, h={h}")
        y = h.acos()
        second = (y - (4 * y).sin() / 4) / (4 * self.pi)
        return (second - h * h * self.area(y)) / (1 - h * h)
