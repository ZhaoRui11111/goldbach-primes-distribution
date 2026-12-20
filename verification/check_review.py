"""Exact finite checks for Rui Zhao's manuscript, revision 5.

Run with Python 3, without -O. These finite checks do not prove the estimates.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd


@lru_cache(None)
def mu(n):
    if n == 1:
        return 1
    return -sum(mu(d) for d in range(1, n) if n % d == 0)


@lru_cache(None)
def mertens(n):
    return sum(mu(d) for d in range(1, n + 1))


@lru_cache(None)
def phi(n):
    return sum(gcd(a, n) == 1 for a in range(n))


@lru_cache(None)
def psi(target, n):
    return sum(gcd(a * (target - a), n) == 1 for a in range(n))


@lru_cache(None)
def ramanujan(q, target):
    return sum(d * mu(q // d) for d in range(1, q + 1) if gcd(q, target) % d == 0)


def check_arithmetic_factor():
    cases = 0
    for target, q, cutoff in product(range(2, 82, 2), range(1, 21), range(1, 21)):
        lhs = sum(
            mertens(cutoff // s) * F(q * s * psi(target, q * s), phi(q * s) ** 2)
            for s in range(1, cutoff + 1)
        ) / psi(target, q)
        rhs = F(q, phi(q) ** 2) * sum(
            F(mu(l) ** 2 * ramanujan(l, target), phi(l) ** 2)
            for l in range(1, cutoff + 1) if gcd(l, q) == 1
        )
        assert lhs == rhs, (target, q, cutoff, lhs, rhs)
        cases += 1
    print("Equation (4), exact rational identities", cases)


def check_spacing():
    limit = 30
    pairs = 0
    for q in range(1, limit + 1):
        counts = Counter()
        for d in range(1, limit + 1):
            g = gcd(q, d)
            for a, h in product(range(q), range(d)):
                if gcd(q, a) > 1 or gcd(d, h) > 1:
                    continue
                v = (F(a, q) - F(h, d)) % 1
                assert q * v.denominator // gcd(q, v.denominator) == q * d // g
                assert (d * v).denominator == q // g
                counts[g, v] += 1
                assert counts[g, v] <= g
                pairs += 1
        for g in {k[0] for k in counts}:
            positions = sorted(v for group, v in counts if group == g)
            following = positions[1:] + [positions[0] + 1]
            assert min(b - a for a, b in zip(positions, following)) >= F(g * g, q * limit**2)
    print("Lemma 4.1, ordered pairs of reduced fractions", pairs)


def check_exponents():
    nu = F(43, 100)
    assert nu - F(3, 7) == F(1, 700)
    assert F(37, 16) * nu == F(1591, 1600)
    assert F(1, 5) + F(1, 8) + F(3, 5) + (F(1, 2) + F(2, 5)) / 32 == F(61, 64)
    assert F(3, 7) < nu < F(16, 37)
    assert F(16, 37) * (F(9, 4) + F(2, 32)) == 1
    print("Exponent checks for Sections 7.2 and 7.3 and the earlier 3/7 example passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_arithmetic_factor()
    check_spacing()
    check_exponents()
