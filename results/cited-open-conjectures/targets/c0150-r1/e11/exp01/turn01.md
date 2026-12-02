```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import prod
import networkx as nx
import numpy as np
import sympy as sp

# With the hanging roots forced equal, (i,j) denotes i copies of A and
# j copies of B conditioned on the same color. Expand the four path edges.
def forced_terms(word):
    terms = Counter()
    for mask in range(16):
        blocks = [word[0]]
        for k, (i, j) in enumerate(word[1:]):
            if mask >> k & 1:
                u, v = blocks[-1]
                blocks[-1] = (u+i, v+j)
            else:
                blocks.append((i, j))
        terms[tuple(sorted(blocks))] += (-1)**mask.bit_count()
    return {k: v for k, v in terms.items() if v}

A, B, AB = (1, 0), (0, 1), (1, 1)
left = forced_terms([A, B, A, AB, B])
right = forced_terms([B, A, B, AB, A])
assert left == right
print("distinct signed monomials in the common forced term:", len(left))

q = sp.symbols("q")
one = sp.Poly(1, q, domain=sp.ZZ)
factor = [one] + [sp.Poly(1-q**j, q, domain=sp.ZZ) for j in range(1, 10)]
D = [prod(factor[1:n+1], start=one) for n in range(10)]

@cache
def cleared(partition):
    return D[sum(partition)].exquo(prod((factor[j] for j in partition), start=one))

def numerator(g):
    edges = list(g.edges)
    terms = Counter()
    for mask in range(1 << len(edges)):
        h = nx.Graph()
        h.add_nodes_from(g)
        h.add_edges_from(e for i, e in enumerate(edges) if mask >> i & 1)
        part = tuple(sorted(map(len, nx.connected_components(h))))
        terms[part] += (-1)**mask.bit_count()
    return sum((c * cleared(part) for part, c in terms.items()), start=0*one)

def root_code(g, v, parent=None):
    return tuple(sorted(root_code(g, u, v) for u in g[v] if u != parent))

@cache
def phi(m):
    return sp.Poly(sp.cyclotomic_poly(m, q), q, domain=sp.ZZ)

pieces = []
nums = []
for n in range(2, 10):
    for g in nx.nonisomorphic_trees(n):
        f = len(nums)
        nums.append(numerator(g))
        for r in sorted({root_code(g, v) for v in g}):
            pieces.append((n, f, r))
print("rooted types by order:", sorted(Counter(n for n, f, r in pieces).items()))
assert len({r for n, f, r in pieces}) == len(pieces)

@cache
def remainder(f, m):
    return nums[f].rem(phi(m))

# Exact modular evaluation of the rational stable specialization, not
# evaluation of a finite-color truncation. All dot products fit in int64.
P = 167772161
assert sp.isprime(P) and 55*(P-1)**2 < 2**63
def evaluator(x):
    p = np.array([0] + [pow((1-pow(x, j, P)) % P, -1, P)
                         for j in range(1, 55)], dtype=np.int64)
    def L(v):
        return int(v @ p[:len(v)]) % P
    def attach(h, child, total):
        k = -child
        k[0] = total
        return np.convolve(h, k) % P
    @cache
    def rooted(r):
        h = np.array([0, 1], dtype=np.int64)
        for t in r:
            child, total = rooted(t)
            h = attach(h, child, total)
        return h, L(h)
    def chain(a, b):
        h, s = a
        for v in (b, a, a, b):
            h = attach(v[0], h, s)
            s = L(h)
        return s
    def difference(r, t):
        a, b = rooted(r), rooted(t)
        return (b[1]*chain(a, b) - a[1]*chain(b, a)) % P
    # Independent check against integer edge-subset numerators for every root.
    for n, f, r in pieces:
        d = prod(1-pow(x, j, P) for j in range(1, n+1)) % P
        assert rooted(r)[1]*d % P == int(nums[f].eval(x)) % P
    return difference

diff = evaluator(3)
counts, delta, ties = Counter(), {}, []
nondiagonal = 0
for (a, f, r), (b, g, t) in combinations(pieces, 2):
    if a+b < 8:
        continue
    nondiagonal += 1
    if a == b:
        passes = remainder(f, 5*a) == remainder(g, 5*a)
        group = ("equal", "same free tree" if f == g else "different free trees",
                 "passes pole" if passes else "fails pole")
    else:
        assert a < b
        # The BABBA chain is longer. Only its all-edges term has a pole
        # at a primitive (2a+3b)-th root; its multiplier is S_A.
        passes = remainder(f, 2*a+3*b).is_zero
        group = ("unequal", "passes pole" if passes else "fails pole")
    # Also evaluate pole-rejected pairs, for an independent global certificate.
    d = diff(r, t)
    counts[group] += 1
    delta[group] = delta.get(group, 1)*d*d % P
    if not d:
        ties.append((a, b, r, t))

print("eligible unordered distinct-rooted pairs:", nondiagonal)
print("eligible identical-rooted diagonals:", sum(2*n >= 8 for n, f, r in pieces))
for group in sorted(counts):
    print(group, "pairs", counts[group], "product of squared differences", delta[group])
print("global product mod", P, "at q=3:", prod(delta.values()) % P)
print("ties at q=3:", len(ties))
if ties:
    diff2 = evaluator(243)
    survivors = [pair for pair in ties if not diff2(pair[2], pair[3])]
    print("ties also at q=243:", len(survivors))
    print("surviving (a,b,rooted child tuples), first 20:", survivors[:20])
```
