"""Check the two auxiliary inequalities directly against Definition 1.
Use breadth-first search in the graph of increasing positions. A shortest
path realizes a shortest same-sign sum. Count all such paths.
"""

from collections import deque
from itertools import combinations


def check(k):
    n, g = 4 * k, 2 * k - 2
    gaps = g, k, 1
    arr = list(range(n))
    arr[0], arr[k], arr[g] = g, 0, k
    start = tuple(arr)
    pending = deque([0])
    dist, ways = {0: 0}, {0: 1}
    while pending:
        pos = pending.popleft()
        for step in gaps:
            end = pos + step
            if end >= n:
                continue
            if end not in dist:
                pending.append(end)
                dist[end] = dist[pos] + 1
                ways[end] = 0
            if dist[end] == dist[pos] + 1:
                ways[end] += ways[pos]
    N = sum(dist[abs(i - x)] for i, x in enumerate(start))
    X = []
    for h in gaps:
        cost = 0
        for j in range(h):
            chain = arr[j::h]
            cost += sum(x > y for x, y in combinations(chain, 2))
            arr[j::h] = sorted(chain)
        X.append(cost)
    if arr != list(range(n)) or X != [1, 1, 0] or N != k or N <= 2 * sum(X):
        raise ValueError(("Claim 2(i)", k, X, N))
    if dist[2 * k] != 2 or ways[2 * k] != 1 or 2 * k <= g:
        raise ValueError(("Claim 2(ii)", k))
    return N, X


if __name__ == "__main__":
    for s in range(5, 257):
        val, count = check(s)
        if s in (5, 16, 64, 256):
            print(f"k={s} N={val} X_per_pass={count} N/(2X)={val / (2 * sum(count))}")
    print("Both failures confirmed for every k from 5 to 256.")
