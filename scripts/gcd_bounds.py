"""Finite checks for the running-gcd bounds. Python 3.10+."""

from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import factorial, gcd, isqrt, lcm


def test(n):
    scale = lcm(*range(1, n + 1))
    full = tuple(range(n))

    # Count inversions by swapping adjacent keys on each chain.
    @lru_cache(None)
    def step(a, h):
        b = list(a)
        x = 0
        for i in range(h, n):
            j = i
            while j >= h and b[j - h] > b[j]:
                b[j - h], b[j] = b[j], b[j - h]
                j -= h
                x += 1
        return tuple(b), x

    def residue(a, g):
        u = list(a)
        for i in range(g):
            u[i::g] = sorted(a[i::g])
        f = sum(abs(i - v) for i, v in enumerate(u))
        m = sum(min((i - v) % g, (v - i) % g) for i, v in enumerate(a))
        return f, m

    tables = []
    for bits in range(1 << (n - 2)):
        gaps = [h for h in range(n - 1, 1, -1) if bits & (1 << (h - 2))] + [1]
        g = [n]
        for h in gaps:
            g.append(h if len(g) == 1 else gcd(g[-1], h))
        div = all(x == h for x, h in zip(g[1:], gaps))
        terms = [
            (g[i], scale // h - (scale // gaps[i - 1] if i else 0))
            for i, h in enumerate(gaps)
        ]
        A = sum((a - b) * (scale // h) for a, b, h in zip(g, g[1:], gaps))
        # Bound scale * 2^64 * B by rounding each nonnegative
        # term of n * sum w_i (sqrt(n*g)-sqrt(n)) outwards.
        unit = 1 << 64
        base = isqrt(n * unit * unit)
        lo = hi = 0
        for a, w in terms:
            if a == 1:
                continue
            z = isqrt(n * a * unit * unit) - base
            lo += n * w * (z - 1)
            hi += n * w * (z + 1)
        B = (lo, hi)
        if A != sum((a - 1) * w for a, w in terms):
            raise ValueError("identity")
        tables.append((gaps, terms, div, A, B))
    costs = [0] * len(tables)
    sums = [0] * (n + 1)
    sumsM = [0] * (n + 1)
    for perm in permutations(full):
        fm = [None] + [residue(perm, g) for g in range(1, n + 1)]
        for g, (f, m) in enumerate(fm[1:], 1):
            if m > f:
                raise ValueError(("residue bound", perm, g, f, m))
            sums[g] += f
            sumsM[g] += m
        for i, (gaps, terms, div, A, B) in enumerate(tables):
            z = perm
            total = W = Z = 0
            for h, (g, w) in zip(gaps, terms):
                f, m = fm[g]
                W += w * f
                Z += w * m
                z, c = step(z, h)
                total += c
            if (
                z != full
                or 2 * scale * total < W
                or W < Z
                or (div and scale * total > 4 * W)
            ):
                raise ValueError((n, perm, gaps, total, W, Z, div))
            costs[i] += total
    for g in range(2, n + 1):
        f = Fraction(sums[g], factorial(n))
        m = Fraction(sumsM[g], factorial(n))
        if (64 * f) ** 2 < n**3 * g or 4 * f * f > 9 * n**3 * g or 9 * m < n * g:
            raise ValueError(("means", n, g, f, m))
    for (gaps, terms, div, A, B), x in zip(tables, costs):
        if 18 * scale * x < n * A * factorial(n):
            raise ValueError(("A", n, gaps))
        lo, hi = B
        if 128 * scale * unit * x < hi * factorial(n) or (
            div and scale * unit * x > 24 * lo * factorial(n)
        ):
            raise ValueError(("B", n, gaps))
    pairs = factorial(n) * len(tables)
    print(n, factorial(n), len(tables), pairs, flush=True)
    step.cache_clear()
    return pairs


if __name__ == "__main__":
    print("n permutations gap_tables pairs")
    print(
        "All tests passed. Total permutation/table pairs:",
        sum(test(n) for n in range(2, 9)),
    )
