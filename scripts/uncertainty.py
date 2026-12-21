"""Finite exact tests for the uncertainty bound and its transfer to Shellsort.
Python 3.10+, standard library. A 1 denotes a low key, so it moves left.
"""

import sys
from collections import defaultdict
from functools import lru_cache
from itertools import pairwise, permutations
from math import comb, factorial, lcm


def require(x, label):
    if not x:
        raise AssertionError(label)


def test(n, real):
    masks = list(range(1 << n))
    sizes = [m.bit_count() for m in masks]
    target = [(1 << k) - 1 for k in sizes]
    fact = factorial(n)
    weight = [fact // comb(n, k) for k in sizes]

    def chain_table(h):
        steps = []
        for i in range(h):
            c = sum(1 << j for j in range(i, n, h))
            a = [0]
            for j in range(i, n, h):
                a.append(a[-1] + (1 << j))
            steps.append((c, a))
        return [sum(a[(m & c).bit_count()] for c, a in steps) for m in masks]

    ops = {h: chain_table(h) for h in range(1, n)}

    def law(a, b):
        return (b**n, [a**k * (b - a) ** (n - k) for k in sizes])

    laws = [law(1, 4), law(1, 2), law(3, 4)]
    F = {}

    def measure(word, state, last):
        # Hamming distance integrated over the n+1 rank thresholds.
        F[word] = sum(w * (u ^ v).bit_count() for w, u, v in zip(weight, state, target))
        values = []
        # Trace each chain back to possible input positions for (6).
        gap = word[-1] if word else n
        support2 = 0
        for r in range(gap):
            slots = set(range(r, n, gap))
            for g in reversed(word[:-1]):
                residues = {i % g for i in slots}
                slots = {i for i in range(n) if i % g in residues}
            support2 += len(slots) ** 2
            if r == 0:
                band = [b for b in word if gap < b < 2 * gap]
                require(3 * gap * len(slots) >= n * len(band), ("band", word))

        for ix, (den, w) in enumerate(laws):
            labels = [0] * n
            for m, x in zip(state, w):
                while m:
                    low = m & -m
                    labels[low.bit_length() - 1] += x
                    m ^= low
            require(all(x >= y for x, y in pairwise(labels)), ("marginal", word, ix))
            v = [x * (den - x) for x in labels]
            U = sum(v)
            values.append(U)
            auto = [sum(a * b for a, b in zip(v, v[k:])) for k in range(n)]
            require(all(x >= y for x, y in pairwise(auto)), ("correlations", word, ix))
            if word:
                h, old = word[-1], last[ix]
                require(
                    U * U * (h * den**2 + 6 * old) >= h * den**2 * old * old,
                    ("recurrence", word, ix),
                )
            # U/den^2 is uncertainty. v16/16 is the total count variance.
            v16 = n * (3 if ix != 1 else 4)
            require(
                12 * support2 * U**2 * 16**3 >= (2 * v16) ** 3 * den**4,
                ("support lower", word, ix),
            )
            require(32 * U**2 <= gap * v16 * den**4, ("support upper", word, ix))
            mismatch = sum(x * (u ^ v).bit_count() for x, u, v in zip(w, state, target))
            require(mismatch * den <= 4 * U, ("threshold upper", word, ix))
            require(
                2 * max(0, U - mismatch * den) ** 2
                <= n * den**4 * (3 if ix != 1 else 4) // 16,
                ("threshold bound", word, ix),
            )
        for h in range(1, word[-1] if word else n):
            cur = [ops[h][m] for m in state]
            measure(word + (h,), cur, values)

    measure((), masks, [])
    require(len(F) == 1 << (n - 1), "prefix count")
    for word, val in F.items():
        if word and word[-1] == 1:
            require(val == 0, ("sorted", word))
    if not real:
        return len(F), 0
    # A separate full permutation test with real chain insertion.
    scale = lcm(*range(1, n))

    @lru_cache(None)
    def step(y, h):
        z = list(y)
        x = 0
        for j in range(h, n):
            while j >= h and z[j] < z[j - h]:
                z[j], z[j - h] = z[j - h], z[j]
                x += 1
                j -= h
        return tuple(z), x

    @lru_cache(None)
    def foot(y):
        return sum(abs(i - v) for i, v in enumerate(y))

    G = defaultdict(int)

    def recurse(y, word, upper, cost, charge, prev):
        f = foot(y)
        G[word] += f
        if upper == 1:
            require(f == 0 and charge <= 2 * scale * cost, ("transfer", word))
        for h in range(1, upper):
            z, c = step(y, h)
            require(h * c <= 2 * f, ("step upper", word, h))
            recurse(
                z,
                word + (h,),
                h,
                cost + c,
                charge + (scale // h - prev) * f,
                scale // h,
            )

    for y in permutations(range(n)):
        recurse(y, (), n, 0, 0, 0)
    require(F == G, ("rank integration", n))
    step.cache_clear()
    foot.cache_clear()
    return len(F), fact * (1 << (n - 2))


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    binary = prefixes = full = 0
    print("n prefixes binary_input_prefix_pairs permutation_table_pairs")
    for n in range(2, limit + 1):
        a, b = test(n, n <= 8)
        prefixes += a
        binary += a * (1 << n)
        full += b
        print(n, a, a * (1 << n), b, flush=True)
    print("Total", prefixes, binary, full)
    print("All tests passed at thresholds 1/4, 1/2, 3/4.")
