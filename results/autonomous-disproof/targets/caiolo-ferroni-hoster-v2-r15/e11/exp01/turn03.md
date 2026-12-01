```python
from functools import lru_cache, reduce
from fractions import Fraction
from math import comb, gcd, isqrt
from collections import Counter
import numpy as np
import sympy as sp

# S(i,p,l) sums normalized augmented dual Chow polynomials of
# (M_i restricted to F) + B_l over rank-p flats F. Normalization for
# rank n means division by (1+x)^n, with t=x/(1+x)^2.
# For p<i, the Newton transfer for exponent k of b_i-1 is
# S_old(p-k,l+k) + S_old(p-k-1,l+k+1).
#
# Compress a Newton path backwards from an active top a. At each i<a
# the largest projected rank is a-1-sum(k_{i+1},...,k_a), until this
# equals i at the next active top j. If negative, the term vanishes.
# Between a and j every intermediate transfer is therefore proper.
# These shifts commute: a gap L=a-j uses L-1 mandatory Boolean points
# and L optional Boolean points, regardless of the distribution of k.
# Restart at j (the proper part of its top recursion has rank <=j-1).
# The gap has Catalan(L-1) possible exponent strings, by the ballot rule.

R = 16
B = 1 << (3 + 2*R + R*(2*R).bit_length())
# Integer packing: each Newton flag count is nonnegative, bounded by the
# number of maximal flags on <=2R-1 points, hence <(2R)^R. The absolute
# flag-to-gamma column sums are <=4^R. Balanced base-B decoding is exact.
C = [[comb(i,j) for j in range(i+1)] for i in range(R+1)]
cat = [comb(2*i,i)//(i+1) for i in range(R+1)]
# A_n = (-1)^n(1+...+x^n)/(1+x)^n, evaluated at t=B.
A = [1,-1]
for n in range(2,R+1):
    A.append(-A[-1]-B*A[-2])
# Inverse under binomial convolution, for F*(B_l).
FB = [1]
for l in range(1,R+1):
    FB.append(-sum(C[l][h]*FB[h]*A[l-h] for h in range(l)))
# D solves for the top in the product with B_l, eliminating the terms
# with the old top and fewer than l external Boolean points.
D = {(d,s):-sum(C[s][h]*FB[h]*A[d+s-h] for h in range(s+1))
     for d in range(1,R+1) for s in range(R-d+1)}

tables = {r:{} for r in range(1,R+1)}
def visit(j, parent, ends):
    for i in range(j+1,R+1):
        L = i-j
        m = L-1
        e = ends+(i,)
        low = i-len(e)
        @lru_cache(None)
        def S(p,l):
            if p<i:
                return sum(C[L][h]*parent(p-m-h,l+m+h)
                           for h in range(max(0,p-m-j),
                                          min(L,p-m-(j-len(ends)))+1))
            assert p==i
            return sum(C[l][h]*S(v,h)*D[i-v,l-h]
                       for v in range(low,i) for h in range(l+1))
        # H*=F*V. Eliminate F* of the top via F*A=1; the normalized
        # coefficient for a proper flat of corank d becomes A_{d-1}.
        val = sum(S(p,0)*A[i-1-p] for p in range(low,i))
        g = []
        for _ in range((i-1)//2+1):
            v = (val+B//2)%B-B//2
            g.append(v)
            val = (val-v)//B
        assert val==0
        tables[i][e] = tuple(g)
        visit(i,S,e)
        S.cache_clear()

visit(0,lambda p,l: FB[l] if p==0 else 0,())

def endpoints(k):
    h = len(k)-1
    e = [len(k)]
    for i in range(len(k),0,-1):
        h -= k[i-1]
        if h<0:
            return None
        if h==i-1:
            if h:
                e.append(h)
            h -= 1
    return tuple(reversed(e))

# Cross-check the original flag computation on its reported four-layer
# example, by summing our compressed coefficients over Newton indices.
for r,expected in [
    (9,(29092043255605525,7252207187182181705,111166731798882120270,
        235108288630778741360,41022808035250324075)),
    (11,(60418115535845264860,61879412793642760316650,2745866505629671142382430,
         19409781564822691030180985,25293683459408385052506605,
         3120052435035879335590910))]:
    from itertools import product
    pos = (2,4,6,r)
    s = [i*3**i for i in range(1,5)]
    acc = [0]*len(expected)
    for ks in product(*(range(min(u,i-1)+1) for i,u in zip(pos,s))):
        k = [0]*r
        mult = 1
        for i,u,v in zip(pos,s,ks):
            k[i-1] = v
            mult *= comb(u,v)
        e = endpoints(k)
        if e is not None:
            for n,v in enumerate(tables[r][e]):
                acc[n] += mult*v
    assert tuple(acc)==expected, (r,acc)
print("Both independent four-layer checks agree.",flush=True)

known = {
    9:[(-9,4),(-1,5),(-1,53)],
    11:[(-17,5),(-3,8),(-1,15),(-1,232)],
    13:[(-5,2),(-1,2),(-1,8),(-3,128),(-1,1024)]
}
def hom(g,p,q):
    y = g[-1]
    pw = q
    for v in g[-2::-1]:
        y = y*p + v*pw
        pw *= q
    return y
def signcert(g,cuts):
    return (g[0]>0 and g[-1]>0 and
            all((-1)**(len(g)-2-j)*hom(g,p,q)>0
                for j,(p,q) in enumerate(cuts)))

for r in range(3,R+1):
    d = (r-1)//2
    P = {}
    paths = 0
    for e,g in tables[r].items():
        mult = 1
        for j,i in zip((0,)+e,e):
            mult *= cat[i-j-1]
        paths += mult
        c = reduce(gcd,g)
        assert c
        P.setdefault(tuple(v//c for v in g),e)
    assert paths==cat[r]
    if r in known:
        cuts = known[r]
    else:
        # Floating point only proposes separators; accept only after
        # exact homogeneous integer sign checks on every direction.
        lo = np.full(d-1,-np.inf)
        hi = np.full(d-1,np.inf)
        for g in P:
            z = np.sort_complex(np.roots(np.array(g[::-1],dtype=float)))
            if len(z)!=d or max(abs(z.imag))>1.e-8 or z[-1].real>=0:
                break
            lo = np.maximum(lo,z.real[:-1])
            hi = np.minimum(hi,z.real[1:])
        if np.all(np.isfinite(lo)) and np.all(lo<hi):
            cuts = []
            for a,b in zip(lo,hi):
                v = -float(np.sqrt(a*b))
                for den in (1,2,4,8,16,32,64,128,256,512,1024,4096,65536,10**9):
                    f = Fraction(v).limit_denominator(den)
                    if a<float(f)<b:
                        break
                cuts.append((f.numerator,f.denominator))
        else:
            cuts = []
    bad = [g for g in P if len(cuts)!=d-1 or not signcert(g,cuts)]
    print("rank",r,"Newton terms",paths,"compositions",len(tables[r]),
          "primitive",len(P),"cuts",cuts,"failed common-cut tests",len(bad),
          flush=True)
    if bad:
        t = sp.Symbol("t")
        for g in bad[:12]:
            q = sp.Poly.from_list(g[::-1],t,domain=sp.ZZ).sqf_part()
            print("  coefficient only; active tops",P[g],"gamma",g,
                  "squarefree degree, all-real count, negative count",
                  (q.degree(),q.count_roots(-sp.oo,sp.oo),q.count_roots(-sp.oo,0)))
```
