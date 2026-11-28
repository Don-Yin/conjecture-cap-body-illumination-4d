"""Audit the literal Lean data by direct Arb integration, independently of the closed forms."""

import re
from collections.abc import Callable

from flint import acb, arb, ctx


def integral(f: Callable, a: arb | int, b: arb | int) -> arb:
    """Require a finite real enclosure from certified complex quadrature."""
    z = acb.integral(f, a, b)
    if not z.is_finite() or not z.imag.contains(0):
        raise ArithmeticError(f"invalid quadrature over {a}..{b}: {z}")
    return z.real


def verify_lean_data(text: str) -> dict:
    """Reconstruct all endpoints from integers and audit each one-sided inequality."""
    sizes = {}
    with ctx.workprec(144):
        pi = arb.pi()
        initial = pi / 2 - (arb(1) / 4).acos()
        beta = (-arb(1) / 4).acos() / 2
        psi = arb("1.20127138942692")
        scale = 100_000_000

        def area(x):
            return integral(lambda t, _: 2 * t.sin() ** 2 / pi, 0, x)

        def miss(x, last):
            if last:
                return arb(1)
            y = (pi / 2 - x).min(psi)
            if y <= beta:
                return 1 - 5 * area(y)
            if not y > beta:
                raise ArithmeticError(f"ambiguous quadrature branch {y} vs {beta}")
            c = y.cos()

            def lens(r, analytic):
                z = c / r
                # The whole complex ball lies away from the cut of acos.
                if analytic and not -1 < z.real < 1:
                    return acb("nan")
                return 2 * r * (z.acos() - beta) / pi

            return 1 - 5 * area(y) + 10 * integral(lens, c / beta.cos(), 1)

        def gauge(x):
            if 3 * x.sin() < 2 * x.cos():
                return arb(0)
            if not 3 * x.sin() >= 2 * x.cos():
                raise ArithmeticError(f"ambiguous quadrature cutoff at {x}")
            z = x.min(pi / 2 - (arb(2) / 3).atan())
            # Use the equivalent unclamped formula on the truncated radius.
            h = (z.cos() - (arb(2) / 3) * z.sin()) / (1 - (arb(2) / 3) ** 2).sqrt()
            return integral(
                lambda t, _: (2 / pi) * t.sin() ** 2 * (t.cos() ** 2 - h * h) / (1 - h * h), 0, h.acos()
            )

        for name, start, end in [("paperRows", 0, 50), ("gaugeRows", 896, 5760)]:
            content = text.split(f"def {name} : List Row := [", 1)[1].split("]", 1)[0]
            rows = [tuple(map(int, m)) for m in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+), (\d+)⟩", content)]
            cursor = start
            for lo, hi, missed, area_lb, gauge_lb in rows:
                if not lo == cursor < hi <= end:
                    raise ValueError(f"{name}: gap, overlap or zero width at {cursor}, {lo}, {hi}")
                cursor = hi
                if name == "paperRows":
                    lhs = initial + (pi / 2 - initial) * lo / 50
                    rhs = initial + (pi / 2 - initial) * hi / 50
                    weight = arb(0)
                else:
                    lhs, rhs = pi * lo / 11520, pi * hi / 11520
                    weight = gauge(lhs)
                cost, reward = area(lhs), miss(rhs, hi == end)
                if not (area_lb <= scale * cost and gauge_lb <= scale * weight and scale * reward <= missed):
                    raise ValueError(
                        f"{name} [{lo},{hi}]: failed enclosure for {area_lb}, {gauge_lb}, {missed}"
                    )
            if cursor != end:
                raise ValueError(f"{name} ends at {cursor}, expected {end}")
            sizes[name] = len(rows)
    return {"quadrature_precision_bits": 144, "independently_enclosed_rows": sizes}
