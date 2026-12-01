```python
from itertools import combinations, permutations, groupby
from collections import Counter
from fractions import Fraction
from math import comb, gcd
import numpy as np
import sympy as sp

# Face order: bottom left, bottom right, top left, top right.
faces = [m for m in range(1, 16) if m not in (6, 9)]
rows = [[(m >> i) & 1 for i in range(4)] for m in faces]
allcycles = (1 << len(faces)) - 1
seed = sum(1 << i for i, m in enumerate(faces) if m.bit_count() == 3)
chars = (0, 2, 3)

ind = {p: {0} for p in chars}
minor_hist = Counter()
for k in range(1, 5):
    perms = [(s, (-1)**sum(s[i] > s[j] for i in range(k) for j in range(i+1, k)))
             for s in permutations(range(k))]
    for I in combinations(range(13), k):
        d = 0
        for J in combinations(range(4), k):
            # All matrix entries are zero or one.
            det = sum(sign for s, sign in perms
                      if all(rows[I[i]][J[s[i]]] for i in range(k)))
            minor_hist[abs(det)] += 1
            d = gcd(d, det)
        b = sum(1 << i for i in I)
        for p in chars:
            if (d if p == 0 else d % p):
                ind[p].add(b)
print("absolute minor histogram:", sorted(minor_hist.items()))
patterns = {}
for p in chars:
    closures = {}
    for b in ind[p]:
        f = sum(1 << i for i in range(13)
                if (b >> i) & 1 or (b | (1 << i)) not in ind[p])
        assert closures.setdefault(f, b.bit_count()) == b.bit_count()
    patterns[p] = set(closures)
    print("characteristic, counts by normal-space rank:", p,
          sorted(Counter(closures.values()).items()))
union = set.union(*patterns.values())
print("field membership:",
      Counter(tuple(p for p in chars if f in patterns[p]) for f in union))
print("seed balances:", [m for i, m in enumerate(faces) if seed >> i & 1],
      "occurs in:", [p for p in chars if seed in patterns[p]])

edges = [(v, v+1) for v in range(9) if v % 3 < 2] + [(v, v+3) for v in range(6)]
edgebit = {e: 1 << i for i, e in enumerate(edges)}
square = []
for v in (0, 1, 3, 4):
    square.append(sum(edgebit[e] for e in
                      [(v,v+1), (v+1,v+4), (v+3,v+4), (v,v+3)]))
cycles = []
for m in faces:
    c = 0
    for i, b in enumerate(square):
        if m >> i & 1:
            c ^= b
    cycles.append(c)
E = np.arange(4096)
gr = np.zeros(4096, dtype=np.int64)
contained = np.zeros(4096, dtype=np.int64)
for i, c in enumerate(cycles):
    contained[(E & c) == c] |= 1 << i
simple = set()
for b in range(4096):
    parent = list(range(9))
    deg = [0]*9
    for i, (v, w) in enumerate(edges):
        if b >> i & 1:
            deg[v] += 1
            deg[w] += 1
            while v != parent[v]:
                v = parent[v]
            while w != parent[w]:
                w = parent[w]
            if v != w:
                parent[v] = w
                gr[b] += 1
    if b and all(d in (0, 2) for d in deg) and gr[b] == b.bit_count()-1:
        simple.add(b)
assert simple == set(cycles) and len(simple) == 13
N = 8192
parity = np.array([(-1)**b.bit_count() for b in range(N)])
bits = [1 << i for i in range(13)]

def compute(bal):
    rank = np.r_[gr + ((contained & (allcycles ^ bal)) != 0), gr+1]
    flat = np.ones(N, dtype=bool)
    for b in bits:
        r = rank.reshape(-1, 2, b)
        flat.reshape(-1, 2, b)[:, 0] &= r[:, 0] < r[:, 1]
    levels = [np.flatnonzero(flat & (rank == k)) for k in range(10)]
    assert levels[0].tolist() == [0] and levels[9].tolist() == [N-1]

    # F[flat] stores F* from the bottom. Subset zeta transforms sum the
    # source coefficients over just the contained flats of each rank.
    F = np.zeros((N, 10), dtype=np.int64)
    F[0, 0] = 1
    for k in range(9):
        z = np.zeros((N, k+1), dtype=np.int64)
        z[levels[k]] = F[levels[k], :k+1]
        assert int(np.abs(z).max()) < 2**40
        for b in bits:
            a = z.reshape(-1, 2, b, k+1)
            a[:, 1] += a[:, 0]
        for j in range(k+1, 10):
            idx = levels[j]
            d = j-k
            term = z[idx] if d % 2 else -z[idx]
            out = F[idx, :j+1]
            for u in range(d+1):
                out[:, u:u+k+1] += term
            F[idx, :j+1] = out
    sums = [list(map(int, F[idx, :k+1].sum(axis=0))) for k, idx in enumerate(levels)]
    h = [0]*10
    xh = [0]*10
    for k, s in enumerate(sums):
        d = 9-k
        for i, a in enumerate(s):
            h[d+i] += (-1)**d * a
            xh[i] += (-1)**d * a
    assert h[-1] == 0 and xh == [0] + h[:-1]
    h = tuple(h[:-1])
    assert h == h[::-1] and h[0] == -int(parity[rank == 9].sum())
    g = []
    for j in range(5):
        g.append(h[j] - sum(a*comb(8-2*i, j-i) for i,a in enumerate(g)))
    assert all(h[j] == sum(a*comb(8-2*i,j-i) for i,a in enumerate(g)
                           if 0 <= j-i <= 8-2*i) for j in range(9))
    return h, tuple(g), tuple(map(len, levels))

result = {}
for f in [seed] + sorted(union - {seed}):
    result[f] = compute(f)
    if f in (seed, 0, allcycles):
        print("pattern, H*, G, flat counts:", f, *result[f], flush=True)

t = sp.symbols("t")
def variations(signs):
    s = [i for i in signs if i]
    return sum(a != b for a,b in zip(s, s[1:]))
def cert(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    left = variations([sp.sign(s.LC()) * (-1)**s.degree() for s in chain])
    right = variations([sp.sign(s.TC()) for s in chain])
    return P.degree(), Q.degree(), left, right

gs = {v[1] for v in result.values()}
certs = {g:cert(g) for g in gs}
print("labelled patterns, distinct H*:", len(result), len(gs))
print("(degree, squarefree degree, V(-inf), V(0)) frequencies:",
      Counter(certs[v[1]] for v in result.values()))
for p in chars:
    print("characteristic, patterns, distinct H*:", p, len(patterns[p]),
          len({result[f][1] for f in patterns[p]}))
for f, (h, g, _) in result.items():
    d, s, l, r = certs[g]
    if min(g) < 0 or g[0] <= 0 or l-r != s:
        print("EXCEPTION:", [faces[i] for i in range(13) if f >> i & 1],
              [p for p in chars if f in patterns[p]], h, g, certs[g])
print("gamma coefficient extrema:", [(min(c), max(c)) for c in zip(*gs)])

# Find simple rational cuts shared by all quartics; all sign tests are exact.
def scaled(g, q):
    a, b = q.numerator, q.denominator
    return sum(c*(-a)**i*b**(4-i) for i,c in enumerate(g))
qs = sorted({Fraction(a,b) for a in range(1,17) for b in range(1,257)})
data = []
for q in qs:
    vals = [scaled(g,q) for g in gs]
    lo, hi = min(vals), max(vals)
    data.append((1 if lo > 0 else -1 if hi < 0 else 0, q, lo, hi))
for sign, group in groupby(data, key=lambda a:a[0]):
    if sign:
        best = min(group, key=lambda a:(a[1].numerator+a[1].denominator, a[1]))
        print("common sign, q, min/max denom(q)^4 G(-q):", *best)
```
