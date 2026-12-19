```python
from collections import Counter
from itertools import combinations, permutations

def mask(vertices):
    return sum(1 << v for v in vertices)

def reach(rows, start, live, skip=None):
    seen = todo = 1 << start
    while todo:
        bit = todo & -todo
        todo ^= bit
        u = bit.bit_length() - 1
        new = rows[u] & live & ~seen
        if skip is not None and u == skip[0]:
            new &= ~(1 << skip[1])
        seen |= new
        todo |= new
    return seen

def test(k, m):
    n = 2*k*m + 2
    X = [tuple(range(2*k*i, 2*k*i+k)) for i in range(m)]
    Y = [tuple(v+k for v in bag) for bag in X]
    arcs = set()
    for i in range(m):
        for bag in (X[i], Y[i]):
            arcs.update(permutations(bag, 2))
        arcs.update(zip(X[i], Y[i]))
        for j in (i-1, i+1):
            if 0 <= j < m:
                arcs.update(zip(Y[i], X[j]))
    for i, z in ((0, n-2), (m-1, n-1)):
        arcs.update((y, z) for y in Y[i])
        arcs.update((z, x) for x in X[i])

    out, inc = [0]*n, [0]*n
    for u, v in arcs:
        assert u != v
        out[u] |= 1 << v
        inc[v] |= 1 << u
    full = (1 << n) - 1
    degrees = Counter((out[v].bit_count(), inc[v].bit_count()) for v in range(n))
    heavy = {(u, v) for u, v in arcs
             if out[u].bit_count() > k and inc[v].bit_count() > k}

    small = (k, m) == (3, 2)
    witness_counts = Counter()
    checked = 0
    for size in range(k):
        for S in combinations(range(n), size):
            live = full ^ mask(S)
            root = (live & -live).bit_length() - 1
            if reach(out, root, live) != live or reach(inc, root, live) != live:
                raise AssertionError(("not strongly k-connected", k, m, S))
            checked += 1
            if small:
                for u, v in arcs:
                    if u not in S and v not in S:
                        if not (reach(out, u, live, (u, v)) & (1 << v)):
                            witness_counts[u, v] += 1

    certified = 0
    for u, v in sorted(arcs):
        if out[u].bit_count() == k:
            S = out[u] ^ (1 << v)
        elif inc[v].bit_count() == k:
            S = inc[v] ^ (1 << u)
        else:
            S = mask(X[v // (2*k)]) ^ (1 << v)
        assert S.bit_count() == k-1 and not (S & ((1 << u) | (1 << v)))
        P = reach(out, u, full ^ S, (u, v))
        if P & (1 << v):
            raise AssertionError(("proposed separator failed", k, m, u, v, S))
        certified += 1
        if small and (u, v) == (Y[0][0], X[1][0]):
            Q = full ^ (P | S)
            print("Example private cut (arc, P, S, Q):", (u, v),
                  *[tuple(i for i in range(n) if B & (1 << i)) for B in (P, S, Q)])

    print(f"k={k} m={m} n={n} arcs={len(arcs)} strong_deletion_sets={checked}"
          f" degrees(out,in)={dict(sorted(degrees.items()))} heavy={len(heavy)}"
          f" critical={certified} b={degrees[k,k]} d={len(arcs)-certified}")
    if small:
        assert set(witness_counts) == arcs
        print("All heavy-arc separators enumerated (witness count -> number of arcs):",
              dict(Counter(witness_counts[e] for e in heavy)))
        print("Adjacency row masks, bit j = head j:", tuple(out))

for k, m in [(3, 2), (3, 3), (3, 4), (3, 8), (3, 16), (2, 2), (4, 3), (5, 2)]:
    test(k, m)
```
