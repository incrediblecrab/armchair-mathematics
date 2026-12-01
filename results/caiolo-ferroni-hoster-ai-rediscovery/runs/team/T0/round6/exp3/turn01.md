```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, perm
from types import SimpleNamespace
import numpy as np
import sympy as sp

def flat_mask(ranks, n):
    flat = np.ones(len(ranks), dtype=bool)
    for i in range(n):
        shape = (-1, 2, 1 << i)
        r = ranks.reshape(shape)
        flat.reshape(shape)[:, 0, :] &= r[:, 0, :] < r[:, 1, :]
    return flat

def factor(cols):
    n = len(cols)
    def rank(m):
        basis = {}
        while m:
            b = m & -m
            m ^= b
            v = cols[b.bit_length() - 1]
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            if v:
                basis[v.bit_length()] = v
        return len(basis)
    rk = np.array([rank(m) for m in range(1 << n)], dtype=np.int16)
    sz = np.array([m.bit_count() for m in range(1 << n)], dtype=np.int16)
    flat = flat_mask(rk, n)
    # Equal types have identical counts of contained subsets of each type.
    ids, types, lookup = [], [], {}
    for m in range(1 << n):
        counts = Counter()
        if m:
            s = (m - 1) & m
            while True:
                counts[ids[s]] += 1
                if s == 0:
                    break
                s = (s - 1) & m
        key = (int(sz[m]), int(rk[m]), bool(flat[m]), tuple(sorted(counts.items())))
        if key not in lookup:
            j = lookup[key] = len(types)
            types.append((*key[:3], key[3] + ((j, 1),)))
        ids.append(lookup[key])
    return SimpleNamespace(n=n, rk=rk, sz=sz, flat=flat, R=int(rk[-1]),
                           types=types, ids=np.array(ids))

def graphic(edges):
    return factor([(1 << u) | (1 << v) for u, v in edges])

wheel = [(i, (i+1) % 4) for i in range(4)] + [(i, 4) for i in range(4)]
bip = [(i, j) for i in range(3) for j in range(3, 6)]
prism = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
P = {"AG": factor(list(range(8,16))), "W": graphic(wheel)}
Q = {"K": graphic(bip), "K-03": graphic(bip[1:]), "T": graphic(prism),
     "T-01": graphic([e for e in prism if e != (0,1)]),
     "T-03": graphic([e for e in prism if e != (0,3)])}
assert all(a.R == 4 for a in P.values()) and all(b.R == 5 for b in Q.values())

def raw_recursion(a, b):
    rank = (a.rk[None,:] + b.rk[:,None] +
            np.minimum(a.R-a.rk[None,:], (b.sz-b.rk)[:,None])).ravel()
    n, R = a.n+b.n, a.R+b.R
    flat = flat_mask(rank, n)
    levels = [np.flatnonzero(flat & (rank == j)) for j in range(R+1)]
    # Absolute chain-expansion bound: at most (n)_R maximal chains,
    # 2^R subchains per maximal chain, and weight l1-norm <= 2^R.
    assert perm(n,R) * 4**R < 2**63
    F = np.zeros((len(rank), R+1), dtype=np.int64)
    F[0,0] = 1
    for k in range(R):
        z = np.zeros((len(rank), k+1), dtype=np.int64)
        z[levels[k]] = F[levels[k], :k+1]
        for i in range(n):
            u = z.reshape(-1, 2, 1 << i, k+1)
            u[:,1] += u[:,0]
        for j in range(k+1, R+1):
            dest = levels[j]
            lower = z[dest]
            d = j-k
            term = np.zeros((len(dest), j+1), dtype=np.int64)
            for shift in range(d+1):
                term[:,shift:shift+k+1] += lower
            F[dest,:j+1] += (-1)**(d+1) * term
    H = [0]*(R+1)
    for k, masks in enumerate(levels):
        d = R-k
        for i, v in enumerate(F[masks,:k+1].sum(axis=0)):
            H[d+i] += (-1)**d * int(v)
    assert H.pop() == 0 and H == H[::-1]
    return flat, rank, H

def flags_check(a, b, rawflat, rawrank):
    R = a.R+b.R
    classes = np.full((len(b.types),len(a.types)), -1, dtype=np.int16)
    levels = [[] for _ in range(R+1)]
    for i, (sx,rx,fx,_) in enumerate(a.types):
        for j, (sy,ry,fy,_) in enumerate(b.types):
            if sx == a.n and fy:
                k = a.R+ry
            elif fx and sy-ry < a.R-rx:
                k = rx+sy
            else:
                continue
            classes[j,i] = k
            levels[k].append((i,j))
    lifted = classes[b.ids[:,None],a.ids[None,:]].ravel()
    assert np.array_equal(lifted >= 0, rawflat)
    assert np.array_equal(lifted[rawflat], rawrank[rawflat])
    flags = {}
    for k in range(1,R+1):
        for i,j in levels[k]:
            v = [0]*(1 << (k-1))
            v[0] = 1
            for p, u in a.types[i][3]:
                for q, w in b.types[j][3]:
                    lower = flags.get((p,q))
                    if lower is not None:
                        off, mult = len(lower), u*w
                        for h,c in enumerate(lower):
                            v[off+h] += mult*c
            flags[i,j] = v
    beta = flags[int(a.ids[-1]), int(b.ids[-1])][:]
    for i in range(R-1):
        bit = 1 << i
        for m in range(len(beta)):
            if m & bit:
                beta[m] -= beta[m^bit]
    assert min(beta) >= 0
    G = [0]*5
    for s in range(1 << (R-2)):
        if not (s & (s << 1)):
            G[s.bit_count()] += beta[(len(beta)-1)^s]
    return G

t = sp.symbols("t")
def variations(signs):
    s = [v for v in signs if v]
    return sum(i != j for i,j in zip(s,s[1:]))

def sturm(g):
    poly = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    sq = poly.sqf_part()
    seq = sq.sturm()
    return (sq.degree(),
            variations([int(sp.sign(p.LC())) * (-1)**p.degree() for p in seq]),
            variations([int(sp.sign(p.eval(0))) for p in seq]))

results = {}
for p,a in P.items():
    for q,b in Q.items():
        for left,right,A,B in [(p,q,a,b),(q,p,b,a)]:
            flat, rank, H = raw_recursion(A,B)
            g = flags_check(A,B,flat,rank)
            rebuilt = [sum(v*comb(8-2*i,k-i) for i,v in enumerate(g)
                           if 0 <= k-i <= 8-2*i) for k in range(9)]
            assert H == rebuilt
            results[left,right] = g
            print(left, right, "flats", int(flat.sum()), "H[0:5]", H[:5],
                  "G", g, "(sqdegree,V-inf,V0)", sturm(g), flush=True)

def cleared(g,s):
    p,q = s.numerator,s.denominator
    return sum(v*p**i*q**(4-i) for i,v in enumerate(g))

def cuts(gs):
    grid = sorted({-Fraction(2)**k for k in range(-16,9)})
    def works(triple):
        return all(sign*cleared(g,s)>0 for g in gs
                   for sign,s in zip((-1,1,-1),triple))
    preferred = (Fraction(-1),Fraction(-1,8),Fraction(-1,32))
    if works(preferred):
        return preferred
    for triple in combinations(grid,3):
        if works(triple):
            return triple
    # If no dyadic-power cuts work, compute certified rational root intervals.
    polys = [sp.Poly.from_list(g[::-1],t,domain=sp.QQ) for g in gs]
    if not all(sturm(g) == (4,4,0) for g in gs):
        return None
    for bits in (16,32,64,128):
        roots = [[ab for ab,m in f.intervals(eps=sp.Rational(1,2**bits))]
                 for f in polys]
        gaps = [(max(r[i][1] for r in roots), min(r[i+1][0] for r in roots))
                for i in range(3)]
        if all(lo < hi for lo,hi in gaps):
            triple = tuple(Fraction(str((lo+hi)/2)) for lo,hi in gaps)
            assert works(triple)
            return triple
    return None

allg = list(results.values())
common = cuts(allg)
print("distinct",len(set(map(tuple,allg))),"global cuts",common)
if common:
    print("minimum positive margins: LC, -q^4G(c1), q^4G(c2), -q^4G(c3), G(0)",
          [min(g[-1] for g in allg)] +
          [min(sig*cleared(g,s) for g in allg) for sig,s in zip((-1,1,-1),common)] +
          [min(g[0] for g in allg)])
else:
    for p in P:
        for q in Q:
            print("paired cuts",p,q,cuts([results[p,q],results[q,p]]))
```
