```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, lcm, prod
from fractions import Fraction
import networkx as nx

# Evaluate the stable rational functions exactly at q=1/2.
Lk = [0] + [Fraction(2**k, 2**k - 1) for k in range(1, 81)]
small, large = 10007, 1000000007
assert all((2**k - 1) % p for p in (small, large) for k in range(1, 81))

def L(f):
    assert f[0] == 0
    return sum(a * Lk[k] for k, a in enumerate(f) if a)

def mul(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                h[i+j] += a*b
    return h

def shape(G, v, parent=None):
    return tuple(sorted(shape(G, w, v) for w in G[v] if w != parent))

@cache
def rootpoly(R):
    f = [0, 1]
    for U in R:
        g = rootpoly(U)
        f = mul(f, [L(g)] + [-a for a in g[1:]])
    return tuple(f)

def moments(R):
    f = rootpoly(R)
    d = lcm(*(a.denominator for a in f))
    g = [a.numerator * (d // a.denominator) for a in f]
    h, M = [1], [None]
    for j in range(1, 11):
        h = mul(h, g)
        M.append(L(h) / d**j)
    return M

def edge_list(G):
    return sorted(tuple(sorted(e)) for e in G.edges())

def forest_terms(B):
    n, edges = len(B), edge_list(B)
    terms = Counter()
    for mask in range(1 << len(edges)):
        parent = list(range(n))
        def find(i):
            while parent[i] != i:
                i = parent[i]
            return i
        for bit, (v, w) in enumerate(edges):
            if mask & (1 << bit):
                parent[find(v)] = find(w)
        part = tuple(sorted(Counter(find(i) for i in range(n)).values()))
        terms[part] += (-1)**mask.bit_count()
    assert sum(map(abs, terms.values())) == 2**(n-1)
    return terms

cores = {}
for b in range(6, 11):
    graphs = list(nx.nonisomorphic_trees(b))
    terms = [forest_terms(B) for B in graphs]
    parts = sorted(set().union(*terms))
    index = {t: i for i, t in enumerate(parts)}
    rows = [[(index[t], c) for t, c in row.items()] for row in terms]
    cores[b] = graphs, parts, rows

def pair_count(counts):
    return sum(comb(k, 2) for k in counts.values())

stats = defaultdict(Counter)
discriminant = dict.fromkeys(cores, 1)
example = None
for r in range(5, 9):
    modules = {}
    for G in nx.nonisomorphic_trees(r):
        if 3 <= max(dict(G.degree()).values()) < r-1:
            for v in G:
                modules.setdefault(shape(G, v), (G, v))
    print("module order, rooted shapes:", r, len(modules))
    for ri, (R, (G, root)) in enumerate(sorted(modules.items())):
        M = moments(R)
        for b, (graphs, parts, rows) in cores.items():
            weights = [prod(M[k] for k in part) for part in parts]
            d = lcm(*(w.denominator for w in weights))
            w = [x.numerator * (d // x.denominator) for x in weights]
            # Every tree in this group has value nums[i]/d.
            nums = [sum(c*w[j] for j, c in row) for row in rows]
            assert min(nums) > 0
            if ri == 0 and b in (6, 10):
                T = nx.rooted_product(graphs[0], G, root)
                assert L(rootpoly(shape(T, next(iter(T))))) == Fraction(nums[0], d)

            def residues(p):
                inv = pow(d, -1, p)
                return [(x % p) * inv % p for x in nums]

            lo, hi = residues(small), residues(large)
            s = stats[b]
            s["products"] += len(nums)
            s["pairs"] += comb(len(nums), 2)
            s["small ties"] += pair_count(Counter(lo))
            s["large ties"] += pair_count(Counter(hi))
            exact_ties = pair_count(Counter(nums))
            s["exact ties"] += exact_ties

            # Squared Vandermonde, accumulated over modules but never
            # comparing different modules. Nonzero certifies separation.
            vdm = 1
            for x, y in combinations(hi, 2):
                vdm = vdm * (x-y) % large
            discriminant[b] = discriminant[b] * vdm**2 % large

            if exact_ties or (example is None and len(set(lo)) < len(lo)):
                for i, j in combinations(range(len(nums)), 2):
                    if lo[i] != lo[j]:
                        continue
                    obj = (r, edge_list(G), root, b, edge_list(graphs[i]), edge_list(graphs[j]))
                    if nums[i] == nums[j]:
                        print("EXACT POINT TIE; needs symbolic test:", obj)
                    elif example is None:
                        example = (obj, lo[i], hi[i], hi[j])

print("b, cores, products, pairs, small ties, large ties, exact ties, discriminant mod", large)
for b, s in stats.items():
    print(b, len(cores[b][0]), *(s[k] for k in
          ("products", "pairs", "small ties", "large ties", "exact ties")), discriminant[b])
print("totals:", dict(sum(stats.values(), Counter())))
print("first rejected small-field tie: ((r, R edges, root, b, B edges, B' edges), shared small residue, separate large residues)")
print(example)
```
