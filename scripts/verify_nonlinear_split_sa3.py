#!/usr/bin/env python3
"""Rational grid, two-step obstruction, small rate values and 35-row dual replay.
The universal inequalities require the Lean proofs.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
import json
import sys


def phi4(b: Fraction) -> Fraction:
    if b <= Fraction(1, 2):
        return 2 * b
    if b <= Fraction(7, 10):
        return Fraction(201, 100) * b - Fraction(1, 200)
    if b <= Fraction(4, 5):
        return Fraction(99, 50) * b + Fraction(2, 125)
    return b + Fraction(4, 5)


def check_nonlinear_split():
    # Exact knot values
    if not (phi4(Fraction(0)) == 0):
        raise ValueError('Check failed: phi4(Fraction(0)) == 0')
    if not (phi4(Fraction(1, 2)) == 1):
        raise ValueError('Check failed: phi4(Fraction(1, 2)) == 1')
    if not (phi4(Fraction(7, 10)) == Fraction(701, 500)):
        raise ValueError('Check failed: phi4(Fraction(7, 10)) == Fraction(701, 500)')
    if not (phi4(Fraction(4, 5)) == Fraction(8, 5)):
        raise ValueError('Check failed: phi4(Fraction(4, 5)) == Fraction(8, 5)')
    if not (phi4(Fraction(1)) == Fraction(9, 5)):
        raise ValueError('Check failed: phi4(Fraction(1)) == Fraction(9, 5)')

    # Universal 2-step closed cycle lower bound (independent of ANY function Phi)
    d1, b1, c1, l1 = Fraction(0), Fraction(43, 56), Fraction(43, 112), Fraction(43, 56)
    d2, b2, c2, l2 = Fraction(129, 310), Fraction(43, 112), Fraction(43, 56), Fraction(4, 5)
    for d, b, c, l in ((d1, b1, c1, l1), (d2, b2, c2, l2)):
        if not (0 <= d < 2 and 0 <= b <= 1 and (0 <= c <= 1)):
            raise ValueError('Check failed: 0 <= d < 2 and 0 <= b <= 1 and (0 <= c <= 1)')
        if not ((2 - d) * c <= b + 2 * d):
            raise ValueError('Check failed: (2 - d) * c <= b + 2 * d')
        if not (l <= Fraction(4, 5) and l <= b + d):
            raise ValueError('Check failed: l <= Fraction(4, 5) and l <= b + d')
    delta = 2 * d1 / (4 - d1) + 2 * d2 / (4 - d2)
    c_lb = (l1 + l2) / delta
    if not (c_lb == Fraction(487729, 72240)):
        raise ValueError(f'unexpected lower bound {c_lb}')
    if not (c_lb < Fraction(169, 25) < Fraction(34, 5) < 7):
        raise ValueError('Check failed: c_lb < Fraction(169, 25) < Fraction(34, 5) < 7')

    # Dense exact rational stress test (worst-case c = min(1, (b+2d)/(2-d)), l = min(4/5, b+d))
    C = Fraction(169, 25)
    min_slack = Fraction(10)
    for di in range(0, 200):
        d = Fraction(di, 100)
        for bi in range(0, 101):
            b = Fraction(bi, 100)
            c = min(Fraction(1), (b + 2 * d) / (2 - d))
            l = min(Fraction(4, 5), b + d)
            slack = phi4(b) - phi4(c) + C * (2 * d / (4 - d)) - l
            if not (slack >= 0):
                raise ValueError(f'violation at d={d}, b={b}: slack={slack}')
            if slack < min_slack:
                min_slack = slack
    return {"c_lb": str(c_lb), "c_ub": "169/25", "grid_min_slack": float(min_slack)}


def check_sa2_all_k():
    table = {}
    for k in range(3, 15):
        num = (k - 1) * (k * k - 3 * k + 3)
        den = k ** 3 - 3 * k * k + 5 * k - 2
        r = Fraction(num, den)
        if not (r < Fraction(k - 1, k)):
            raise ValueError('Check failed: r < Fraction(k - 1, k)')
        if k > 3:
            if not (r > table[k - 1]):
                raise ValueError('Check failed: r > table[k - 1]')
        table[k] = r
    if not (table[3] == Fraction(6, 13)):
        raise ValueError('Check failed: table[3] == Fraction(6, 13)')
    if not (table[4] == Fraction(21, 34)):
        raise ValueError('Check failed: table[4] == Fraction(21, 34)')
    if not (table[5] == Fraction(52, 73)):
        raise ValueError('Check failed: table[5] == Fraction(52, 73)')
    if not (table[6] == Fraction(105, 136)):
        raise ValueError('Check failed: table[6] == Fraction(105, 136)')
    if not (table[7] == Fraction(186, 229)):
        raise ValueError('Check failed: table[7] == Fraction(186, 229)')
    if not (Fraction(21, 26) - table[4] == Fraction(42, 221)):
        raise ValueError('Check failed: Fraction(21, 26) - table[4] == Fraction(42, 221)')
    return {str(k): str(table[k]) for k in range(3, 8)}


UPPER35 = [
    [574,1,4,0,6,8,0], [486,0,5,2,3,9,7], [250,6,3,0,8,12,6],
    [108,0,11,6,10,18,0], [108,12,2,0,11,14,7], [108,6,5,0,8,16,4],
    [54,22,1,0,12,24,4], [108,4,7,0,12,14,0], [108,8,3,0,7,14,4],
    [34,0,6,3,7,9,0], [658,14,2,0,9,18,4], [250,3,3,0,4,9,7],
    [1478,2,5,0,3,9,0], [486,0,5,2,3,9,0], [54,0,12,1,3,24,7],
    [908,6,3,0,8,9,7], [438,0,3,2,5,6,7], [341,5,2,0,7,14,2],
    [280,0,15,12,16,18,0], [1095,5,1,0,6,12,2], [9523,2,1,0,1,2,4],
    [108,0,10,11,14,16,0], [179,2,3,0,5,10,2], [1816,6,1,0,4,8,4],
    [1920,3,3,0,2,9,7], [108,0,7,7,8,12,7], [658,6,3,0,3,4,0],
    [330,2,2,0,1,6,5], [54,0,15,21,23,24,0], [408,0,9,10,12,18,7],
    [574,6,1,0,2,8,7], [108,2,6,0,7,14,4], [408,0,9,12,16,18,5],
    [837,1,3,0,4,8,2], [574,2,3,0,6,8,7],
]


def canonical(sites):
    s = sorted(set(sites))
    if len(s) <= 1:
        return tuple(s if not s else [0])
    if any(i + k == 2 * j for i, j, k in combinations(s, 3)):
        return None
    gaps = [v - u for u, v in zip(s, s[1:])]
    g = gcd(*gaps)
    q = tuple(x // g for x in gaps)
    return min(q, q[::-1])


def eval_sa3_dual(rows):
    total = Counter()
    for w, a, d, x, y, z, mask in rows:
        if not (w > 0 and d > 0 and x < y < z and 0 <= mask < 8):
            raise ValueError("invalid row")
        edge = (a, a + d, a + 2 * d)
        u = (x, y, z)
        pos = [v for i, v in enumerate(u) if mask & (1 << i)]
        neg = [v for v in u if v not in pos]
        for r in range(len(neg) + 1):
            for part in combinations(neg, r):
                sites = pos + list(part)
                coeff = w * ((-1) ** r)
                total[canonical(sites)] += 2 * coeff
                for v in edge:
                    total[canonical(sites + [v])] -= coeff
    total.pop(None, None)
    const = total.pop(())
    slope = -total.pop((0,))
    res = {k: v for k, v in total.items() if v != 0}
    return const, slope, res


def check_sa3_dual():
    const, slope, res = eval_sa3_dual(UPPER35)
    if not (const == 7776 and slope == 20165 and (res == {(2, 9, 12): -54})):
        raise ValueError('Check failed: const == 7776 and slope == 20165 and (res == {(2, 9, 12): -54})')
    if not (Fraction(8, 21) < Fraction(952, 2475) < Fraction(const, slope) < Fraction(6, 13)):
        raise ValueError('Check failed: Fraction(8, 21) < Fraction(952, 2475) < Fraction(const, slope) < Fraction(6, 13)')
    if not (Fraction(952, 2475) - Fraction(8, 21) == Fraction(64, 17325)):
        raise ValueError('Check failed: Fraction(952, 2475) - Fraction(8, 21) == Fraction(64, 17325)')
    if not (Fraction(const, slope) - Fraction(952, 2475) == Fraction(9704, 9981675)):
        raise ValueError('Check failed: Fraction(const, slope) - Fraction(952, 2475) == Fraction(9704, 9981675)')
    # 4 negative corruption tests
    corrupt_ok = 0
    for idx, bad in ((0, UPPER35[0][0] + 1), (2, 0), (4, UPPER35[0][3]), (6, 8)):
        mod = [r[:] for r in UPPER35]
        mod[0][idx] = bad
        try:
            c2, s2, r2 = eval_sa3_dual(mod)
            if not (c2 == 7776 and s2 == 20165 and r2 == {(2, 9, 12): -54}):
                corrupt_ok += 1
        except ValueError:
            corrupt_ok += 1
    if not (corrupt_ok == 4):
        raise ValueError('Check failed: corrupt_ok == 4')
    return {"const": const, "slope": slope, "upper": f"{const}/{slope}", "corruptions_rejected": corrupt_ok}


def main():
    out = {
        "nonlinear_split": check_nonlinear_split(),
        "sa2_sample": check_sa2_all_k(),
        "sa3_dual": check_sa3_dual(),
        "status": "ALL_CHECKS_PASSED",
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
