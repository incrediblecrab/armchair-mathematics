```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import prod
import networkx as nx

A = (3, 998244353)
B = (7, 167772161)
MAX_N = 12 * 7

def evaluator(q, p):
    den = [(1 - pow(q, j, p)) % p for j in range(1, MAX_N + 1)]
    D = prod(den) % p
    assert D != 0
    kernel = (0,) + tuple(pow(d, -1, p) for d in den)

    def L(f):
        assert f[0] == 0 and len(f) <= len(kernel)
        return sum(x * y for x, y in zip(f, kernel)) % p

    def mul(f, g):
        h = [0] * (len(f) + len(g) - 1)
        for i, x in enumerate(f):
            if x:
                for j, y in enumerate(g):
                    h[i + j] += x * y
        return tuple(v % p for v in h)

    @cache
    def rooted(shape):
        f = (0, 1)
        for child in shape:
            g, s = rooted(child)
            f = mul(f, (s,) + tuple(-v for v in g[1:]))
        return f, L(f)

    @cache
    def moments(shape):
        f, s = rooted(shape)
        power = f
        m = [1, s]
        for j in range(2, 8):
            power = mul(power, f)
            m.append(L(power))
        return tuple(m)

    return moments, D

mom_a, D_a = evaluator(*A)
mom_b, D_b = evaluator(*B)

def rooted_representatives(tree):
    @cache
    def shape(v, parent):
        return tuple(sorted(shape(w, v) for w in tree[v] if w != parent))
    reps = {}
    for v in sorted(tree):
        reps.setdefault(shape(v, None), v)
    return list(reps.items())

def signed_partitions(tree):
    k = len(tree)
    edges = list(tree.edges())
    assert set(tree) == set(range(k))
    weights = Counter()
    for mask in range(1 << len(edges)):
        parent = list(range(k))
        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v
        for i, (u, v) in enumerate(edges):
            if (mask >> i) & 1:
                parent[find(u)] = find(v)
        sizes = tuple(sorted(Counter(find(v) for v in tree).values()))
        weights[sizes] += (-1) ** mask.bit_count()
    assert sum(abs(c) for c in weights.values()) == 1 << (k - 1)
    return tuple(weights.items())

def value(terms, m, p):
    return sum(c * prod(m[j] for j in sizes) for sizes, c in terms) % p

bases = [(K, signed_partitions(K), len(K) == 4 and max(dict(K.degree()).values()) == 3)
         for k in range(4, 8) for K in nx.nonisomorphic_trees(k)]
assert len(bases) == 22 and sum(claw for _, _, claw in bases) == 1

print("D84(a), D84(b):", D_a, D_b)
print("columns: |B| blocks rooted_orbits root_pairs comparisons ties_a ties_ab "
      "claw_ties_a claw_ties_a_with_unequal_M2 claw_ties_ab_with_unequal_M2_at_a "
      "prod_split_delta2_a prod_delta2_b_on_a_ties claw_prod_split_delta2_a")

total = Counter()
all_prod_a = all_prod_b = all_claw_prod = 1
for n in range(7, 13):
    counts = Counter()
    prod_a = prod_b = claw_prod = 1
    for block in nx.nonisomorphic_trees(n):
        reps = rooted_representatives(block)
        ms = [mom_a(shape) for shape, _ in reps]
        assert len({m[1] for m in ms}) == 1
        pairs = list(combinations(range(len(reps)), 2))
        counts["blocks"] += 1
        counts["orbits"] += len(reps)
        counts["pairs"] += len(pairs)
        for K, terms, claw in bases:
            vals = [value(terms, m, A[1]) for m in ms]
            if claw:
                assert all(x == (m[1]**4 - 3*m[1]**2*m[2] + 3*m[1]*m[3] - m[4]) % A[1]
                           for x, m in zip(vals, ms))
            counts["comparisons"] += len(pairs)
            for i, j in pairs:
                d = (vals[i] - vals[j]) % A[1]
                if d:
                    prod_a = prod_a * d*d % A[1]
                    if claw:
                        claw_prod = claw_prod * d*d % A[1]
                    continue
                counts["ties_a"] += 1
                unequal = ms[i][2] != ms[j][2]
                if claw:
                    counts["claw_a"] += 1
                    counts["claw_a_unequal"] += unequal
                mi, mj = (mom_b(reps[t][0]) for t in (i, j))
                assert mi[1] == mj[1]
                db = (value(terms, mi, B[1]) - value(terms, mj, B[1])) % B[1]
                prod_b = prod_b * db*db % B[1]
                if db == 0:
                    counts["ties_ab"] += 1
                    counts["claw_ab_unequal"] += int(claw and unequal)
                    print("SURVIVOR: block_edges, base_edges, roots, M2(a), M2(b):",
                          sorted(block.edges()), sorted(K.edges()), (reps[i][1], reps[j][1]),
                          (ms[i][2], ms[j][2]), (mi[2], mj[2]), flush=True)
    keys = ("blocks", "orbits", "pairs", "comparisons", "ties_a", "ties_ab",
            "claw_a", "claw_a_unequal", "claw_ab_unequal")
    print(n, *(counts[k] for k in keys), prod_a, prod_b, claw_prod, flush=True)
    total.update(counts)
    all_prod_a = all_prod_a * prod_a % A[1]
    all_prod_b = all_prod_b * prod_b % B[1]
    all_claw_prod = all_claw_prod * claw_prod % A[1]

assert total["blocks"] == 973 and total["orbits"] == 7776
assert total["comparisons"] == 22 * total["pairs"]
print("TOTAL", *(total[k] for k in keys), all_prod_a, all_prod_b, all_claw_prod)
```
