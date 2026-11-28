"""Check all extrema in the hand proof with Arb; no coefficient table or Lean inputs.

Run: python scripts/check-frame-mixture.py  (requires python-flint).
"""
from flint import arb, ctx


def extrema():
    pi, one = arb.pi(), arb(1)
    p, c, fee = arb(5) / 6, arb(27) / 5, one / 100
    b5, b8 = (arb(5) / 3).sqrt(), one  # tan(half-separation)
    caps = (arb(5) / 2, arb(7) / 5)  # tan(clipping angle)
    frames = ((p, 5, 10, b5), (1 - p, 8, 24, b8))
    # Endpoints in t = tan(r); None represents +infinity (r = pi/2).
    ends = [arb(0), one / arb(15).sqrt(), 1 / caps[0], one / arb(3).sqrt(),
            1 / caps[1], 1 / b5, arb(7).sqrt() / 3, one, None]
    if not all(a < b for a, b in zip(ends[:-2], ends[1:-1], strict=True)):
        raise ArithmeticError(f"uncertain order of endpoints: {ends}")
    # 0: guaranteed hit, 1: constant clipped caps, 2: overlapping variable caps,
    # 3: disjoint variable caps. At a join, test each side with its own formula.
    modes = [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 2), (3, 2), (3, 3)]

    def deficit(t, mode, large):
        area = pi / 2 if t is None else t.atan() - t / (1 + t*t)  # pi*A(r)
        value = -c * area - (pi * fee if large else 0)
        for state, (weight, n, pairs, b), cap in zip(mode, frames, caps, strict=True):
            if state == 0:
                continue
            a = cap if state == 1 else (one / t if t is not None else arb(0))
            miss = pi - n * (a.atan() - a / (1 + a*a))
            if state != 3:
                miss += pairs * (a.atan() - b.atan() - (a - b) / (1 + a*a))
            value += weight * miss
        return value

    summary = []
    for i, (lo, hi, mode) in enumerate(zip(ends[:-1], ends[1:], modes, strict=True)):
        L, G = arb(0), arb(0)
        for state, (weight, n, pairs, b) in zip(mode, frames, strict=True):
            if state >= 2:
                h = pairs if state == 2 else 0
                L += weight * (n - h)
                G += weight * h * b
        # dD/dr has the sign of -c*t^2 + G*t + L; only the larger root can be a maximum.
        disc = G*G + 4*c*L
        candidates = [lo, hi]
        if disc >= 0:
            t = (G + disc.sqrt()) / (2*c)
            if not (t <= lo or (hi is not None and t >= hi)):
                if not (t > lo and (hi is None or t < hi)):
                    raise ArithmeticError(f"piece {i + 1}: uncertain location of root {t} in ({lo}, {hi})")
                candidates.append(t)
        elif not disc < 0:
            raise ArithmeticError(f"piece {i + 1}: uncertain discriminant {disc}")
        values = [deficit(t, mode, i >= 6) for t in candidates]
        if not all(v <= 0 for v in values):
            raise ArithmeticError(f"piece {i + 1}: could not certify D <= 0 at {candidates}: {values}")
        ceiling = max(int((v * 10**6).upper().ceil().fmpz()) for v in values)
        summary.append((len(candidates), ceiling))
    return summary


if __name__ == "__main__":
    with ctx.workprec(128):
        low = extrema()
    with ctx.workprec(256):
        high = extrema()
    if low != high:
        raise ArithmeticError(f"128-bit result {low} differs from 256-bit result {high}")
    print("pieces (candidates tested, upper bound on 10^6 D):", high)
