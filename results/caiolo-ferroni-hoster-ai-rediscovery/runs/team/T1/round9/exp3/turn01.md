```python
from itertools import combinations, permutations
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
import networkx as nx
import numpy as np
import sympy as sp

E = list(combinations(range(7), 2))
bit = {e: 1 << j for j, e in enumerate(E)}
def mask(edges):
    return sum(bit[tuple(sorted(e))] for e in edges)
def edges(s):
    return [e for e in E if s & bit[e]]

reps = sorted((mask(g.edges()) for g in nx.graph_atlas_g() if len(g) == 7),
              key=lambda s: (s.bit_count(), s))
assert len(reps) == 1044
perms = list(permutations(range(7)))
images = np.array([[bit[tuple(sorted((p[a], p[b])))] for p in perms]
                   for a, b in E], dtype=np.int32)
N = 1 << 21
iso = np.full(N, -1, dtype=np.int16)
for i, s in enumerate(reps):
    orbit = np.zeros(len(perms), dtype=np.int32)
    for j in range(21):
        if s >> j & 1:
            orbit |= images[j]
    assert np.all(iso[orbit] == -1)
    iso[orbit] = i
assert iso.min() == 0

constraints = [(mask(combinations(X, 2)), 2*k-3)
               for k in range(4, 8) for X in combinations(range(7), k)]
rank = []
for s in reps:
    if all((s & clique).bit_count() <= cap for clique, cap in constraints):
        rank.append(s.bit_count())
    else:
        rank.append(max(rank[int(iso[s ^ bit[e]])] for e in edges(s)))
ranks = np.asarray(rank, dtype=np.int8)[iso]
extra = np.zeros(N, dtype=np.int32)
for j in range(21):
    b = 1 << j
    a = ranks.reshape(-1, 2*b)
    extra.reshape(-1, 2*b)[:, :b] |= b * (a[:, :b] == a[:, b:]).astype(np.int32)
assert rank[-1] == 11

@cache
def sub(m):
    a = np.arange(m+1, dtype=np.int32)
    return a[(a & m) == a]

parity = np.asarray([(-1)**s.bit_count() for s in reps], dtype=np.int8)
@cache
def compute(i):
    s, r = reps[i], rank[i]
    if not s:
        return (1,), (1,), (1,), (1,)
    subs = (sub(s & 1023)[None, :] | (sub(s >> 10)[:, None] << 10)).ravel()
    ids = iso[subs]
    mu = int(parity[ids[ranks[subs] == r]].sum())
    counts = np.bincount(ids[(extra[subs] & s) == 0], minlength=len(reps))
    assert counts[i] == 1
    counts[i] = 0

    byrank = [[0]*(k+1) for k in range(r)]
    flags = [0]*(1 << (r-1))
    flags[0] = 1
    for j in np.flatnonzero(counts):
        j = int(j)
        k, n = rank[j], int(counts[j])
        assert k < r
        aj, _, _, fj = compute(j)
        for h, v in enumerate(aj):
            byrank[k][h] += n*v
        if k:
            start = 1 << (k-1)
            for h, v in enumerate(fj):
                flags[start+h] += n*v

    A = [0]*(r+1)
    for k, row in enumerate(byrank):
        d = r-k
        sign = (-1)**(d+1)
        for h, v in enumerate(row):
            for l in range(d+1):
                A[h+l] += sign*v
    H = A.copy()
    for k, row in enumerate(byrank):
        d = r-k
        for h, v in enumerate(row):
            H[h+d] += (-1)**d*v
    assert H.pop() == 0
    assert A == A[::-1] and H == H[::-1] and H[0] == (-1)**r*mu

    beta = flags.copy()
    for j in range(r-1):
        b = 1 << j
        for m in range(len(beta)):
            if m & b:
                beta[m] -= beta[m ^ b]
    G = [0]*((r-1)//2+1)
    for u in range(1 << max(0, r-2)):
        if not (u & (u << 1)):
            G[u.bit_count()] += beta[(len(beta)-1) ^ u]
    assert all(v > 0 for v in G)
    assert H == [sum(G[j]*comb(r-1-2*j, h-j) for j in range(len(G))
                     if 0 <= h-j <= r-1-2*j) for h in range(r)]
    return tuple(A), tuple(H), tuple(G), tuple(flags)

t = sp.symbols("t")
def variations(signs):
    a = [v for v in signs if v]
    return sum(p != q for p, q in zip(a, a[1:]))
@cache
def sturm(g):
    P = sp.Poly.from_list(list(g[::-1]), t, domain=sp.ZZ)
    Q = P.sqf_part()
    chain = Q.sturm() if Q.degree() else [Q]
    plus = [int(sp.sign(p.LC())) for p in chain]
    minus = [v*(-1)**p.degree() for p, v in zip(chain, plus)]
    zero = [int(sp.sign(p.eval(0))) for p in chain]
    return (P.degree(), Q.degree(), variations(minus), variations(zero), variations(plus))

def run(i):
    _, h, g, _ = compute(i)
    d, q, vm, v0, vp = sturm(g)
    if vm-v0 != q:
        print("FAILURE edges, rank, H ascending, G ascending, Sturm:",
              edges(reps[i]), rank[i], h, g, (d,q,vm,v0,vp), flush=True)
    return g

core = mask(combinations((0,1,2,3),2)) | mask(combinations((0,4,5,6),2))
cross = [(a,b) for a in (1,2,3) for b in (4,5,6)]
brace = defaultdict(list)
for k in range(10):
    for B in combinations(cross,k):
        i = int(iso[core | mask(B)])
        assert rank[i] == 10 + bool(k)
        brace[k].append((i,run(i)))
print("braces k, labeled count, graph classes, distinct G:",
      [(k,len(v),len({i for i,g in v}),len({g for i,g in v})) for k,v in brace.items()])
for B in [(), ((1,4),), ((1,4),(1,5)), ((1,4),(2,5)),
          ((1,4),(1,5),(1,6)), ((1,4),(2,5),(3,6)), tuple(cross)]:
    i = int(iso[core | mask(B)])
    g = run(i)
    print("B", B, "rank", rank[i], "G", g, "Sturm(deg,sqf,V-,V0,V+)", sturm(g))
print("brace phase complete", flush=True)

byr = defaultdict(set)
st = Counter()
for i, s in enumerate(reps):
    g = run(i)
    byr[rank[i]].add(g)
    st[sturm(g)] += 1
print("all graphs: rank, graph classes, distinct G:",
      [(r,rank.count(r),len(gs)) for r,gs in sorted(byr.items())])
print("distinct H:",len({compute(i)[1] for i in range(len(reps))}))
print("Sturm(deg,sqf,V-,V0,V+) -> graph classes:",sorted(st.items()))

def sign_at_minus(g, a):
    p, q = -a.numerator, a.denominator
    v = sum(c*p**j*q**(len(g)-1-j) for j,c in enumerate(g))
    return (v>0)-(v<0)
for r, gs in sorted(byr.items()):
    d = max(len(g)-1 for g in gs)
    if d < 2:
        continue
    for mesh in (1, 2, 4, 8, 16, 64):
        grid = sorted({Fraction(mesh+j,mesh)*Fraction(2)**e
                       for e in range(-18,10) for j in range(mesh)})
        cuts = []
        for a in grid:
            if all(sign_at_minus(g,a) == (-1)**(len(cuts)+1) for g in gs):
                cuts.append(a)
                if len(cuts) == d-1:
                    break
        if len(cuts) == d-1:
            break
    print("rank",r,"common cuts from zero:",[str(-a) for a in cuts],
          "complete:",len(cuts)==d-1)
```
