"""Independent finite audit of the half-length Shellsort construction.

Each bit position of a Python int represents a different binary input.
A 1 input means a low key. Sorting increasing puts the ones first.
No random numbers, permutation sampling, local comparator scheduling,
or shared verifier code is used.
"""

import sys
from fractions import Fraction
from math import comb


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def inputs(bits):
    """Truth tables for projections on the binary cube of dimension bits."""
    width = 1 << bits
    full = (1 << width) - 1
    columns = []
    # Alternate runs of 0 and 1. Repeated doubling avoids huge integer division.
    for a in range(bits):
        run = 1 << a
        v = ((1 << run) - 1) << run
        size = run * 2
        while size < width:
            v |= v << size
            size *= 2
        require(v.bit_count() == width // 2, ("projection", bits, a))
        columns.append(v)
    return full, columns


def sorted_chains(x, gap):
    """Sort entire binary chains by threshold counts at all positions."""
    y = list(x)
    for start in range(gap):
        chain = x[start::gap]
        if len(chain) == 2:
            a, b = chain
            y[start::gap] = [a | b, a & b]
        elif len(chain) == 3:
            a, b, c = chain
            y[start::gap] = [a | b | c, (a & b) | (a & c) | (b & c), a & b & c]
        else:
            raise ArithmeticError(("unexpected chain length", gap, start))
    return y


def run_prefix(m, d, j, variables, exterior):
    x = [exterior] * (2 * m)
    for col in range(d + 1):
        x[j + col] = variables[2 * col]
        x[m + j + col] = variables[2 * col + 1]
    for step in range(d):
        x = sorted_chains(x, m - step)
    left, right = j + d, m + j
    h = m - d
    require(left < h and right - left == h and right + h >= 2 * m, "target chain")
    return x[left], x[right]


def strict_excursions(variables, full):
    """Truth table of the strict column-prefix criterion by exact counts."""
    counts = [full]
    eligible = full
    for a, low in enumerate(variables, 1):
        high = full ^ low
        counts = [((v & high) | (w & low)) for v, w in zip(counts + [0], [0] + counts)]
        if a % 2 == 0 and a < len(variables):
            # Partial sum must be positive, meaning more than a/2 lows.
            for bad in counts[: a // 2 + 1]:
                eligible &= full ^ bad
    k = len(variables) // 2
    require(counts[k].bit_count() == comb(2 * k, k), "balanced input count")
    return eligible & counts[k], counts[k]


def local(k):
    # With n = 6k, d=k-1, all three possible target pairs are tested.
    m, d = 3 * k, k - 1
    full, variables = inputs(2 * k)
    event, balanced = strict_excursions(variables, full)
    central = list(range(d, m - 2 * d))
    require(len(central) == 3, "pair count")
    for j in central:
        a, b = run_prefix(m, d, j, variables, 0)
        c, e = run_prefix(m, d, j, variables, full)
        # Chain sorting is coordinatewise monotone. Equality of both
        # operands at both extremes covers every possible exterior.
        require(a == c and b == e, ("outside dependence", k, j))
        if k == 1:
            event = variables[1] & (full ^ variables[0])
        crossing = b & (full ^ a)
        require(crossing & (full ^ balanced) == 0, ("off-median", k, j))
        require(crossing == event, ("prefix criterion", k, j))
    hits = crossing.bit_count()
    require(hits * k == comb(2 * k - 2, k - 1), ("Catalan count", k))
    probability = Fraction(hits, comb(2 * k, k))
    require(probability == Fraction(1, 4 * k - 2), ("probability", k))
    print(k, 2 * m, 1 << (2 * k), hits, probability, flush=True)


def pratt():
    """Check all binary inputs up to length 20 for the suffix.
    The inversion counts are tested separately from the chain sorter.
    """
    total = 0
    for n in range(5, 21):
        _full, x = inputs(n)
        hs = set()
        u = 1
        while 4 * u < n:
            v = u
            while 4 * v < n:
                hs.add(v)
                v *= 3
            u *= 2
        done = set()
        for h in sorted(hs, reverse=True):
            for old in done:
                for a in range(n - old):
                    require((x[a + old] & ~x[a]) == 0, ("order lost", n, old, h))
            if 12 * h < n:
                for delta in range(2 * h, n, h):
                    for a in range(n - delta):
                        require(
                            (x[a + delta] & ~x[a]) == 0, ("distant inversion", n, h)
                        )
            else:
                require((n + h - 1) // h <= 12, ("long chain", n, h))
            for start in range(h):
                # Binary sorting by an insertion network with dummy
                # comparisons after the insertion has finished.
                for right in range(start + h, n, h):
                    for a in range(right, start, -h):
                        x[a - h], x[a] = x[a - h] | x[a], x[a - h] & x[a]
            done.add(h)
        for a in range(n - 1):
            require((x[a + 1] & ~x[a]) == 0, ("unsorted", n))
        total += 1 << n
    print("Suffix binary inputs checked", total)


if __name__ == "__main__":
    high = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    if not 1 <= high <= 12:
        raise SystemExit("Choose a maximum from 1 through 12.")
    print("k n binary_patterns crossing_patterns permutation_probability")
    for k in range(1, high + 1):
        local(k)
    total = sum(4**i for i in range(1, high + 1))
    print("Local patterns across window sizes", total)
    print("Local pattern / position / exterior combinations", 6 * total)
    pratt()
    print("All identities verified.")
