```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

# Type (d,k,e): ambient dimension, nonsingular rank, determinant modulo 3.
# The nonsingular part has diagonal (1,...,1,e); rank zero has determinant 1.
types = [(d,k,e) for d in range(10) for k in range(d+1)
         for e in ((1,2) if k else (1,))]
zero = (0,0,1)
Cs = [(0,), (1,), (2,), (0,1), (0,2), (1,2)]

@cache
def points(d):
    if not d:
        return np.zeros((0,0), dtype=np.int16)
    A = ((np.arange(1,3**d)[:,None] // (3**np.arange(d))) % 3).astype(np.int16)
    return A[A[np.arange(len(A)), (A != 0).argmax(axis=1)] == 1]

def rank3(A):
    A = A.copy()
    i = 0
    for j in range(A.shape[1]):
        p = np.flatnonzero(A[i:,j])
        if not len(p):
            continue
        h = i + int(p[0])
        A[[i,h]] = A[[h,i]]
        A[i] = A[i] * A[i,j] % 3
        A[i+1:] = (A[i+1:] - A[i+1:,j:j+1] * A[i]) % 3
        i += 1
    return i

hyper, spans, sizes = {}, {}, {}
for T in types:
    d,k,e = T
    A = points(d)
    diag = np.zeros(d, dtype=np.int16)
    diag[:k] = 1
    if k:
        diag[k-1] = e
    q = (A*A @ diag) % 3
    for C in Cs:
        keep = np.isin(q,C)
        spans[T,C] = rank3(A[keep]) == d
        sizes[T,C] = int(keep.sum())

    # Enumerate projective covectors defining hyperplanes. On the nonsingular
    # coordinates the inverse diagonal equals the original diagonal over F_3.
    row = Counter()
    hits_rad = (A[:,k:] != 0).any(axis=1)
    if hits_rad.any():
        row[d-1,k,e] = int(hits_rad.sum())
    for v in (0,1,2):
        m = int(((~hits_rad) & (q == v)).sum())
        if m:
            # An isotropic normal splits off a hyperbolic plane of det -1.
            child = (d-1,k-2,(-e)%3) if v == 0 else (d-1,k-1,(e*v)%3)
            row[child] += m
    assert all(U in types for U in row)
    assert sum(row.values()) == (3**d-1)//2
    hyper[T] = row

# inc[T][i] counts ALL dimension-i subspaces by type, before flat filtering.
inc = {}
for T in types:
    d = T[0]
    paths = Counter({T:1})
    by_rank = {d:dict(paths)}
    denom = total = 1
    for j in range(1,d+1):
        nxt = Counter()
        for V,v in paths.items():
            for U,u in hyper[V].items():
                nxt[U] += v*u
        paths = nxt
        denom *= (3**j-1)//2
        assert all(m % denom == 0 for m in paths.values())
        by_rank[d-j] = {U:m//denom for U,m in paths.items()}
        total, rem = divmod(total*(3**(d-j+1)-1), 3**j-1)
        assert not rem and sum(by_rank[d-j].values()) == total
    inc[T] = by_rank
    if d:
        for C in Cs:
            assert sizes[T,C] == sum(m for U,m in by_rank[1].items() if spans[U,C])

t = sp.symbols("t")

def variations(seq):
    s = [1 if v > 0 else -1 for v in seq if v != 0]
    return sum(a != b for a,b in zip(s,s[1:]))

results = {}
for C in Cs:
    @cache
    def flags(T, mask):
        if not mask:
            return 1
        i = mask.bit_length()
        rest = mask ^ (1 << (i-1))
        return sum(m*flags(U,rest) for U,m in inc[T][i].items() if spans[U,C])

    # Independent bottom-row incidence computation: F=B^{-1}, H*=F Z.
    @cache
    def augmented(T):
        if T == zero:
            return (1,)
        d = T[0]
        F = [0]*(d+1)
        for i in range(d):
            for U,m in inc[T][i].items():
                if spans[U,C]:
                    scale = -m*(-1)**(d-i)
                    for h,v in enumerate(augmented(U)):
                        for j in range(d-i+1):
                            F[h+j] += scale*v
        return tuple(F)

    for n in (7,8,9):
        for a in (1,-1):
            T = (n,n,a%3)
            assert spans[T,C]
            full = (1 << (n-1))-1
            beta = [flags(T,mask) for mask in range(full+1)]
            for j in range(n-1):
                for mask in range(full+1):
                    if mask & (1<<j):
                        beta[mask] -= beta[mask ^ (1<<j)]
            assert min(beta) >= 0
            G = [0]*((n-1)//2+1)
            for S in range(1 << (n-2)):
                if not S & (S<<1):
                    G[S.bit_count()] += beta[full ^ S]
            H = [0]*(n+1)
            for i in range(n+1):
                for U,m in inc[T][i].items():
                    if spans[U,C]:
                        for j,v in enumerate(augmented(U)):
                            H[n-i+j] += m*(-1)**(n-i)*v
            expected = [0]*(n+1)
            for j,c in enumerate(G):
                for h in range(n-2*j):
                    expected[j+h] += c*comb(n-1-2*j,h)
            assert H == expected
            P = sp.Poly.from_list(G[::-1],t,domain=sp.QQ)
            sq = P.sqf_part()
            st = sq.sturm()
            vm = variations([f.LC()*(-1)**f.degree() for f in st])
            vz = variations([f.eval(0) for f in st])
            results[n,a,C] = (sizes[T,C],tuple(G),sq.degree(),vm,vz)
            if vm-vz != sq.degree():
                print("DEFICIT", n,a,C,"H* ascending",H[:-1],flush=True)
    flags.cache_clear()
    augmented.cache_clear()

groups = defaultdict(list)
for (n,a,C),record in sorted(results.items()):
    negC = tuple(sorted((-u)%3 for u in C))
    assert record == results[n,(-1)**n*a,negC]
    groups[n,record].append((a,tuple(-1 if u==2 else u for u in C)))
for (n,(N,G,d,vm,vz)),cases in groups.items():
    print("n",n,"(a,C)",cases,"points",N,"G",G,"sqdeg",d,"V(-inf),V(0)",(vm,vz))

# Seek simple common rational cuts, with alternating strict signs for every
# polynomial of the same rank. These are checkable without a Sturm implementation.
grid = sorted({Fraction(-p,q) for p in range(1,81) for q in range(1,81)},reverse=True)
def cleared(G,z):
    p,q = z.numerator,z.denominator
    return sum(c*p**j*q**(len(G)-1-j) for j,c in enumerate(G))

for n in (7,8,9):
    polys = {r[1] for (nn,a,C),r in results.items() if nn==n}
    degree = (n-1)//2
    regions = []
    for z in grid:
        vals = [cleared(g,z) for g in polys]
        sign = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        if not regions or regions[-1][0]!=sign:
            regions.append((sign,[]))
        regions[-1][1].append(z)
    cuts = []
    for sign,region in regions:
        if sign == (-1)**(len(cuts)+1):
            cuts.append(min(region,key=lambda z:(abs(z.numerator)+z.denominator,z.denominator)))
            if len(cuts)==degree-1:
                break
    if len(cuts)==degree-1 and all(g[0]>0 and g[-1]>0 for g in polys):
        print("n",n,"common cuts from 0 toward -infinity",list(map(str,cuts)),
              "min |den^degree G(cut)|",[min(abs(cleared(g,z)) for g in polys) for z in cuts])
print("Checked",len(results),"cases; flag expansion and B^{-1}Z agree in every case.")
```
