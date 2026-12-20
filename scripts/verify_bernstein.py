"""Exact check of the 204 cubic pieces in Theorem 1. Python standard library.

Run with python3 -B scripts/verify_bernstein.py from the repository root.
The inputs below come from the equations in the paper. This computation is
independent of the 64-case partition in Lean. All divisions use Fraction.
"""
from fractions import Fraction as F
from itertools import combinations


KNOTS = (F(0), F(1, 2), F(7, 10), F(4, 5), F(1))
CAP = F(4, 5)
SLOPE = F(169, 25)
# Lines are stored as (intercept, slope), in the order of the first table.
LINES = tuple((t, F(0)) for t in KNOTS) + ((CAP, F(-1)),) + tuple(
    (2*t, -2-t) for t in KNOTS
)


def phi(x):
    if x <= F(1, 2):
        return 2*x
    if x <= F(7, 10):
        return F(201, 100)*x - F(1, 200)
    if x <= CAP:
        return F(99, 50)*x + F(2, 125)
    return x + CAP


def abscissas():
    points = {F(0), F(2)}
    for (x, p), (y, q) in combinations(LINES, 2):
        if p != q:
            d = (y-x)/(p-q)
            if 0 < d < 2:
                points.add(d)
    return sorted(points)


def cleared_slack(d, line, slope):
    x, p = line
    b = x + p*d
    if not (0 <= d <= 2 and 0 <= b <= 1):
        raise ValueError(f"Endpoint outside the closed domain: d={d}, b={b}")
    if d == 2:
        return F(0)  # Limit after multiplication by 2-d. No division by zero.
    c = min(F(1), (b+2*d)/(2-d))
    loss = min(CAP, b+d)
    return (2-d)*((4-d)*(phi(b)-phi(c)-loss) + 2*slope*d)


def coefficients(u, v, line, slope):
    a, b, c, e = (cleared_slack(u+(v-u)*i/3, line, slope) for i in range(4))
    r = 27*b - 8*a - e
    s = 27*c - a - 8*e
    return a, (2*r-s)/18, (2*s-r)/18, e


class NegativeCoefficient(ValueError):
    """The indicated cubic fails the nonnegativity certificate."""


def verify(slope):
    points = abscissas()
    if len(points) != 26 or len(LINES) != 11:
        raise ValueError("Unexpected partition")
    counts = []
    for line in LINES:
        x, p = line
        count = 0
        for u, v in zip(points, points[1:]):
            if not 0 <= x + p*(u+v)/2 <= 1:
                continue
            for i, value in enumerate(coefficients(u, v, line, slope)):
                if not isinstance(value, F):
                    raise TypeError("Inexact arithmetic")
                if value < 0:
                    raise NegativeCoefficient(
                        f"slope {slope}, B(d)={x}+({p})d, interval [{u},{v}], "
                        f"coefficient {i} = {value}"
                    )
            count += 1
        counts.append(count)
    if counts != [25]*5 + [24, 0, 16, 15, 14, 10]:
        raise ValueError(f"Unexpected retained piece counts: {counts}")
    return sum(counts)


def main():
    pieces = verify(SLOPE)
    try:
        verify(F(0))
    except NegativeCoefficient:
        pass
    else:
        raise ValueError("Corruption check failed: slope zero passed")
    print(f"PASS at slope {SLOPE}: {pieces} pieces, {4*pieces} nonnegative "
          "Bernstein coefficients. Rejected slope zero.")


if __name__ == "__main__":
    main()
