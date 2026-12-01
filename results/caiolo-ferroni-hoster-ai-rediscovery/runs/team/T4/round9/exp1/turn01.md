```python
from itertools import combinations, permutations
from functools import cache
from collections import Counter
import numpy as np
import sympy as sp

V = tuple(range(7))
edges = list(combinations(V, 2))
bit = {e: 1 << j for j, e in enumerate(edges)}
N = 1 << len(edges)
E = N - 1
masks = np.arange(N, dtype=np.int32)
pc = np.array([s.bit_count() for s in range(2048)], dtype=np.uint8)
size = pc[masks & 2047] + pc[masks >> 11]

# The Laman inequalities for 2 and 3 vertices hold in every simple graph.
ind = size <= 11
for k in (4, 5, 6):
    for W in combinations(V, k):
        induced = sum(bit[e] for e in combinations(W, 2))
        ind &= size[masks & induced] <= 2*k - 3

# Subset maximum of the cardinalities of independent sets.
rank = np.where(ind, size, np.uint8(0))
for j in range(21):
    b = 1 << j
    a = rank.reshape(-1, 2*b)
    np.maximum(a[:, b:], a[:, :b], out=a[:, b:])
assert rank[E] == 11

cyclic = np.ones(N, dtype=bool)
for j in range(21):
    b = 1 << j
    a = rank.reshape(-1, 2*b)
    cyclic.reshape(-1, 2*b)[:, b:] &= a[:, b:] == a[:, :b]
flats = np.flatnonzero(cyclic[::-1]).astype(np.int32)

images = np.array([
    [bit[tuple(sorted((p[u], p[v])))] for u, v in edges]
    for p in permutations(V)
], dtype=np.int32).T.copy()
orb = np.full(N, -1, dtype=np.int32)
reps = []
for ff in flats:
    f = int(ff)
    if orb[f] >= 0:
        continue
    orbit = np.zeros(images.shape[1], dtype=np.int32)
    for j in range(21):
        if f & (1 << j):
            orbit |= images[j]
    assert np.all(cyclic[E ^ orbit]) and np.all(orb[orbit] == -1)
    orb[orbit] = len(reps)
    reps.append(f)

ranks = [f.bit_count() + int(rank[E ^ f]) - 11 for f in reps]
ids = orb[flats]
norb = len(reps)
up = []
for i, f in enumerate(reps):
    weights = np.bincount(ids[(flats & f) == f], minlength=norb)
    assert weights[i] == 1
    weights[i] = 0
    row = [[] for _ in range(11)]
    for j in np.flatnonzero(weights):
        j = int(j)
        assert ranks[i] < ranks[j]
        row[ranks[j]].append((j, int(weights[j])))
    up.append(row)
print("Dual flats and S7-orbits:", len(flats), norb, flush=True)

@cache
def flag(i, rankmask):
    if not rankmask:
        return 1
    first = rankmask & -rankmask
    k = first.bit_length() - 1
    return sum(w * flag(j, rankmask ^ first) for j, w in up[i][k])

def gamma(i):
    k = ranks[i]
    r = 10 - k
    full = (1 << (r-1)) - 1
    h = [flag(i, m << (k+1)) for m in range(full+1)]
    for p in range(r-1):
        b = 1 << p
        for m in range(full+1):
            if m & b:
                h[m] -= h[m ^ b]
    assert min(h) >= 0
    g = [0] * ((r-1)//2 + 1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[full ^ s]
    return g

# Independent polynomial recurrence: Props. 4.6-4.7 give K H = W,
# K(F,J)=(-1)^gap*(1+...+x^gap), W(F,E)=(-x)^corank.
order = sorted(range(norb), key=ranks.__getitem__, reverse=True)
def chow_at(x):
    kernel = [(-1)**k * sum(x**a for a in range(k+1)) for k in range(11)]
    val = [0] * norb
    for i in order:
        k = ranks[i]
        val[i] = (-x)**(10-k) - sum(
            kernel[l-k] * sum(w*val[j] for j, w in up[i][l])
            for l in range(k+1, 11)
        )
    return val
checks = [chow_at(x) for x in range(11)]

def bottom(D):
    c = E ^ D
    added = sum(b for b in bit.values() if c & b and rank[c ^ b] < rank[c])
    return int(orb[D | added])

cases = {
    "K1,3": [(0,3),(0,4),(0,5)],
    "P4": [(0,3),(0,4),(1,4)],
    "P3+K2": [(0,3),(0,4),(1,5)],
    "3K2": [(0,3),(1,4),(2,5)],
    "P3": [(0,3),(0,4)],
    "2K2": [(0,3),(1,4)],
    "K2": [(0,3)],
    "empty": []
}
cross = [bit[u,v] for u in range(3) for v in range(3,6)]
boardcounts = Counter(bottom(sum(ds)) for k in range(4) for ds in combinations(cross,k))
assert len(boardcounts) == 8 and sum(boardcounts.values()) == 130

def sturm_certificate(p):
    q = p.sqf_part()
    chain = q.sturm()
    def variations(signs):
        nonzero = [int(sp.sign(a)) for a in signs if a != 0]
        return sum(a != b for a,b in zip(nonzero,nonzero[1:]))
    return (q.degree(), variations(z.LC()*(-1)**z.degree() for z in chain),
            variations(z.eval(0) for z in chain), variations(z.LC() for z in chain))

x = sp.symbols("x")
for name, ds in cases.items():
    D = sum(bit[e] for e in ds)
    i = bottom(D)
    r = 10 - ranks[i]
    assert rank[E ^ D] == 11 and r == 10-len(ds)
    g = gamma(i)
    # For the dual, spanning subsets are complements of primal independent sets.
    counts = np.bincount(size[ind & ((masks & D) == 0)], minlength=12)
    assert g[0] == sum((-1)**(11-k)*int(n) for k,n in enumerate(counts))
    G = sp.Poly.from_list(g[::-1], gens=x, domain=sp.QQ)
    H = sp.Poly(sum(c*x**k*(1+x)**(r-1-2*k) for k,c in enumerate(g)), x, domain=sp.QQ)
    assert all(H.eval(a) == checks[a][i] for a in range(11))
    cuts = [sp.S.Zero] + [-sp.Integer(2)**e for e in range(-16,17)]
    brackets = [(str(a),str(b)) for a,b in zip(cuts,cuts[1:]) if G.eval(a)*G.eval(b)<0]
    print(name, "boards", boardcounts[i], "rank", r, "gamma", g,
          "G(sqfdeg,V-inf,V0,V+inf)", sturm_certificate(G),
          "H(sqfdeg,V-inf,V0,V+inf)", sturm_certificate(H),
          "gamma brackets from zero", brackets, flush=True)
```
