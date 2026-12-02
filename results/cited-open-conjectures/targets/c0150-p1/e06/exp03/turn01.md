```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

import networkx as nx
import numpy as np

def parents(G, root):
    ids, out = {root: 0}, []
    for u, v in nx.bfs_edges(G, root):
        ids[v] = len(ids)
        out.append(ids[u])
    return tuple(out)  # vertex j+1 has parent out[j]

def rooted(pa):
    children = [[] for _ in range(len(pa) + 1)]
    for v in range(len(pa), 0, -1):
        children[pa[v-1]].append(tuple(sorted(children[v])))
    return tuple(sorted(children[0]))

def histogram(pa, steps):
    n = len(pa) + 1
    zero = np.zeros(1 << (n-1), dtype=np.uint8)
    colors = [zero]
    a, b = zero + 1, zero.copy()
    for u, step in zip(pa, steps):
        c = (colors[u] + step) % 3
        colors.append(c)
        a += (c == 0)
        b += (c == 1)
    c = n - a - b
    # Root color 0 is fixed above. Cyclic shifts give root colors 1 and 2.
    hist = sum(np.bincount(i * (n+1) + j, minlength=(n+1)**2)
               for i, j in ((a, b), (b, c), (c, a)))
    assert hist.sum() == 3 << (n-1)
    return hist.astype("<u2").tobytes()

groups = {}
sample = None
for n, expected in zip(range(9, 15), (47, 106, 235, 551, 1301, 3159)):
    masks = np.arange(1 << (n-1), dtype=np.uint16)
    steps = [1 + ((masks >> k) & 1).astype(np.uint8) for k in range(n-1)]
    bins = defaultdict(list)
    for G in nx.nonisomorphic_trees(n):
        pa = parents(G, 0)
        bins[histogram(pa, steps)].append(pa)
    assert sum(map(len, bins.values())) == expected
    groups[n] = [v for v in bins.values() if len(v) > 1]
    sizes = Counter(map(len, groups[n]))
    print("CORE", n, "trees", expected, "distinct_histograms", len(bins),
          "nonsingleton_sizes", dict(sorted(sizes.items())),
          "pairs", sum(comb(s, 2)*v for s, v in sizes.items()), flush=True)
    if sample is None and groups[n]:
        A, B = groups[n][0][:2]
        h = np.frombuffer(histogram(A, steps), dtype="<u2").reshape(n+1, n+1)
        coeffs = {(a,b,n-a-b): int(h[a,b]) for a in range(n+1) for b in range(a+1)
                  if 0 <= n-a-b <= b and h[a,b]}
        sample = (A, B)
        print("EXAMPLE parents", A, B, "common monomial-basis coefficients", coeffs)

p, q = 998244353, 3
L = (0,) + tuple(pow(1-pow(q, k, p), -1, p) for k in range(1, 71))

def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return tuple(v % p for v in out)

def apply(mom, poly):
    assert poly[0] == 0 and len(poly) <= len(mom)
    return sum(a*b for a, b in zip(mom, poly)) % p

def evaluator(mom):
    @cache
    def rec(T):
        P = (0, 1)
        for U in T:
            child, total = rec(U)
            P = mul(P, (total,) + tuple(-x for x in child[1:]))
        return P, apply(mom, P)
    return rec

ordinary = evaluator(L)
gadgets = []
for r, expected in ((3,2), (4,4), (5,9)):
    roots = {rooted(parents(G, v)) for G in nx.nonisomorphic_trees(r) for v in G}
    assert len(roots) == expected
    for R in sorted(roots):
        P, _ = ordinary(R)
        power, moments = (1,), [0]
        for j in range(1, 15):
            power = mul(power, P)
            moments.append(apply(L, power))
        gadgets.append((r, R, evaluator(tuple(moments))))

@cache
def lift(T, R):
    return tuple(sorted(R + tuple(lift(U, R) for U in T)))

if sample is not None:
    Ts = tuple(rooted(pa) for pa in sample)
    print("EXAMPLE q,p", q, p, "core residues", [ordinary(T)[1] for T in Ts],
          "P3 center-root lift residues", [ordinary(lift(T, ((), ())))[1] for T in Ts])

total_pairs = total_tests = total_hits = 0
overall_product = 1
for n, buckets in groups.items():
    pairs = core_hits = tests = hits = 0
    product = 1
    for bucket in buckets:
        Ts = [rooted(pa) for pa in bucket]
        ijs = list(combinations(range(len(Ts)), 2))
        pairs += len(ijs)
        core_hits += sum(ordinary(Ts[i])[1] == ordinary(Ts[j])[1] for i,j in ijs)
        for r, R, rec in gadgets:
            vals = [rec(T)[1] for T in Ts]
            assert vals == [ordinary(lift(T, R))[1] for T in Ts]
            for i, j in ijs:
                d = (vals[i] - vals[j]) % p
                product = product * d*d % p
                tests += 1
                if d == 0:
                    hits += 1
                    print("RESIDUE HIT", n, r, "rooted gadget", R,
                          "core parents", bucket[i], bucket[j], "residue", vals[i])
    print("LIFTS", n, "core_pairs", pairs, "core_residue_ties", core_hits,
          "lift_pair_tests", tests, "lift_residue_ties", hits,
          "squared_difference_product", product, flush=True)
    total_pairs += pairs
    total_tests += tests
    total_hits += hits
    overall_product = overall_product * product % p
print("TOTAL core_pairs, lift_comparisons, lift_ties, product_mod_p:",
      total_pairs, total_tests, total_hits, overall_product)
```
