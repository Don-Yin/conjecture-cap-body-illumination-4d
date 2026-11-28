"""The appendix relaxation, the rank split, and a certified two-row strengthening."""

from fractions import Fraction
from warnings import catch_warnings, filterwarnings

from flint import arb
from scipy.optimize import OptimizeWarning, linprog

from .geometry import SCALE, TICKS, Row, Sphere, lower, upper

DUAL = (240, 59, 50)  # (area, gauge, common denominator)


def baseline(s: Sphere, bins: int = 50) -> tuple[list[arb], list[Row]]:
    """The published uniform angular nodes and one-sided coefficient rounding."""
    nodes = [s.start + (s.pi / 2 - s.start) * i / bins for i in range(bins + 1)]
    rows = [Row(i, i + 1, upper(s.miss(nodes[i + 1])), lower(s.area(nodes[i])), 0) for i in range(bins)]
    return nodes, rows


def value50(s: Sphere, nodes: list[arb], rows: list[Row]) -> tuple[int, Fraction]:
    """Exact primal and dual: only the area budget is tight at the worst column."""
    opt, i = max((Fraction(r.miss, r.area), i) for i, r in enumerate(rows))
    if not nodes[i + 1] < s.pi / 4:
        raise AssertionError(f"active bin not fully below 45 degrees: {i}, {nodes[i + 1]}")
    return i, opt


def rank_branches(s: Sphere, nodes: list[arb], rows: list[Row]) -> list[dict]:
    """Split on the fifth radius; integer order statistics induce linear count rows."""
    c = [-r.miss / SCALE for r in rows]
    a = [r.area / SCALE for r in rows]
    big = [int(x >= s.pi / 4) for x in nodes[:-1]]
    cases = []

    def solve(label, cuts, rhs):
        with catch_warnings():
            filterwarnings("ignore", category=OptimizeWarning, message="Unrecognized options detected.*")
            res = linprog(
                c,
                A_ub=[a, *cuts],
                b_ub=[1, *rhs],
                method="highs-ds",
                options={"threads": 1, "parallel": False},
            )
        if res.status not in (0, 2):
            raise RuntimeError(f"LP status {res.status} in rank branch {label}: {res.message}")
        cases.append(
            {
                "fifth_bin": label,
                "objective": -res.fun if res.status == 0 else None,
                "status": "optimal" if res.status == 0 else "infeasible",
            }
        )

    solve("at_most_45_degrees_or_fewer_than_five_caps", [big], [4])
    for j in range(len(rows)):
        if nodes[j + 1] <= s.pi / 4:
            continue
        # For caps 1..5: phi_5 in (max(a_j, pi/4),a_{j+1}]. If a 6th
        # exists, phi_6 <= pi/2 - phi_5. Entire bins only when counting tails.
        lim = s.pi / 2 - nodes[j].max(s.pi / 4)
        above_fifth = [int(i > j) for i in range(len(rows))]
        tail = [int(x >= lim) for x in nodes[:-1]]
        top = [-int(i >= j) for i in range(len(rows))]
        solve(j, [big, above_fifth, tail, top], [5, 4, 5, -5])
    return cases


def enhanced(s: Sphere) -> list[Row]:
    """Coarsen the tick mesh, keeping only intervals certified by one fixed dual."""
    u, v, d = DUAL
    end = 90 * TICKS
    i = 14 * TICKS
    rows = []
    while i < end:
        lo = s.tick(i)
        a, w = lower(s.area(lo)), lower(s.gauge(lo))
        left, right = i, end + 1
        while left + 1 < right:
            mid = (left + right) // 2
            if d * upper(s.miss(s.tick(mid))) <= u * a + v * w:
                left = mid
            else:
                right = mid
        if left <= i:
            raise ValueError(f"no certified interval beyond tick {i}: area={a} weight={w}")
        r = Row(i, left, upper(s.miss(s.tick(left))), a, w)
        if d * r.miss > u * r.area + v * r.gauge:
            raise AssertionError(f"invalid dual column {r}")
        rows.append(r)
        i = left
    return rows
