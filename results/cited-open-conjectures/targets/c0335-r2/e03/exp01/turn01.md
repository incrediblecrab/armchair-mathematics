```python
from fractions import Fraction
import networkx as nx

K = 80
S = 10**9

# Parent arrays have root 0 and parent[v] < v for v > 0.
def greedy(degrees):
    p = [-1]
    for v, d in enumerate(degrees):
        assert v < len(p)
        p.extend([v] * (d - int(v != 0)))
    assert len(p) == len(degrees)
    return tuple(p)

def twice_wiener(p):
    n = len(p)
    s = [1] * n
    for v in range(n - 1, 0, -1):
        s[p[v]] += s[v]
    return 2 * sum(t * (n - t) for t in s[1:])

def distance_product(p, x):
    # The root distance sum counts every nonroot subtree mass once.
    # Crossing an edge subtracts its descendant mass and adds its complement.
    s = x.copy()
    for v in range(len(p) - 1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(s[1:])] + [0] * (len(p) - 1)
    for v in range(1, len(p)):
        y[v] = y[p[v]] + s[0] - 2 * s[v]
    return y

def bounds(p):
    x = [1] * len(p)
    for _ in range(K):
        x = distance_product(p, x)
    y = distance_product(p, x)
    ratios = [Fraction(a, b) for a, b in zip(y, x)]
    return min(ratios), max(ratios)

def side(H, v, parent):
    return tuple(sorted(side(H, w, v) for w in H[v] if w != parent))

def grid(lo, hi):
    return (lo * S).__floor__(), (hi * S).__ceil__()

print("K =", K, "; intervals are integer endpoints in units of 1/10^9")
for m in range(6, 14):
    n = 3 * m
    C = greedy([4] * (m - 1) + [2] + [1] * (2 * m))
    cl, cu = bounds(C)
    greedy_w2 = twice_wiener(greedy([4] * (m - 2) + [3, 3] + [1] * (2 * m)))
    cores = raw = 0
    records = []
    for H in nx.nonisomorphic_trees(m):
        if max(dict(H.degree()).values()) > 4:
            continue
        cores += 1
        bfs = list(nx.bfs_edges(H, 0))
        order = [0] + [v for u, v in bfs]
        idx = {v: i for i, v in enumerate(order)}
        core = (-1,) + tuple(idx[u] for u, v in bfs)
        seen = set()
        for a, b in H.edges():
            if max(H.degree(a), H.degree(b)) > 3:
                continue
            raw += 1
            # This unordered pair classifies a tree with one marked edge:
            # deleting that edge leaves two rooted, unordered trees.
            key = tuple(sorted((side(H, a, b), side(H, b, a))))
            if key in seen:
                continue
            seen.add(key)
            mark = tuple(sorted((idx[a], idx[b])))
            leaves = tuple(i for i, v in enumerate(order)
                           for _ in range(4 - int(i in mark) - H.degree(v)))
            assert len(leaves) == 2 * m
            p = core + leaves
            records.append((twice_wiener(p), p, mark))

    records.sort(key=lambda rec: rec[0])
    assert records[0][0] >= greedy_w2
    survivors = sum(w2 * cu.denominator < n * cu.numerator
                    for w2, p, mark in records)

    # A Wiener rejection against C need not rule out being the closest
    # positive gap. Prune that second comparison only against a rival upper bound.
    evaluated = []
    best_u = None
    for w2, p, mark in records:
        if best_u is not None and w2 * best_u.denominator > n * best_u.numerator:
            break
        lo, hi = bounds(p)
        evaluated.append((lo, hi, p, mark))
        best_u = hi if best_u is None else min(best_u, hi)
    tl = min(row[0] for row in evaluated)
    best = min(evaluated, key=lambda row: row[1])
    bl, tu, bp, bm = best
    unique = all(row is best or row[0] > tu for row in evaluated)
    gl, gu = tl - cu, tu - cl

    print(f"m={m} n={n} cores={cores} raw_marks={raw} distinct={len(records)} "
          f"2Wgreedy={greedy_w2} min2W={records[0][0]} Wiener_survivors={survivors} "
          f"refined_for_min={len(evaluated)}")
    print("  C:", grid(cl, cu), "family_min:", grid(tl, tu),
          "min_gap:", grid(gl, gu), "unique_closest:", unique)
    print("  best core parents for vertices 1..m-1:", bp[1:m], "marked edge:", bm)
    if tu < cl:
        print("  COUNTEREXAMPLE: U(T) =", tu, "L(C) =", cl,
              "positive cross-product =",
              cl.numerator * tu.denominator - tu.numerator * cl.denominator)
    elif gl <= 0:
        print("  UNRESOLVED: enclosures do not certify the sign")
```
