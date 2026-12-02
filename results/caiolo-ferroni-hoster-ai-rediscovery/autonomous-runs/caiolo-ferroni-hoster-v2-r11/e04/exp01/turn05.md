```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from fractions import Fraction
from math import comb, gcd

@lru_cache(None)
def flag_map(r):
    L = [[Counter() for _ in range(r+1)] for _ in range(r//2+1)]
    for T in range(1 << (r-1)):
        if T & (T << 1):
            continue
        D = ((1 << r)-1) ^ T
        I = D
        while True:
            ends = [0]+[k for k in range(1,r+1) if I >> (k-1) & 1]+[r+1]
            gaps = [b-a for a,b in zip(ends,ends[1:])]
            for j,start in enumerate(ends[:-1]):
                e = gaps[:]
                e[j] -= 1
                P = list(accumulate(v for v in e if v))
                K = sum(1 << (v-1) for v in P[:-1])
                L[T.bit_count()][start][K] += (-1)**((D ^ I).bit_count())
            if not I:
                break
            I = (I-1) & D
    return [[[(k,c) for k,c in col.items() if c] for col in row] for row in L]

@lru_cache(None)
def gauss(n,k,s):
    if k==0 or k==n:
        return 1
    return gauss(n-1,k,s)+s**(n-k)*gauss(n-1,k-1,s)

@lru_cache(None)
def columns(r,s):
    f = []
    for I in range(1 << (r-1)):
        v,n = 1,r
        for i in range(r-1,0,-1):
            if I >> (i-1) & 1:
                v *= gauss(n,i,s)
                n = i
        f.append(v)
    out = []
    for F in ([(2 if I&1 else s+1)*v for I,v in enumerate(f)], f):
        G = [[sum(c*F[k] for k,c in col) for col in row] for row in flag_map(r)]
        # Columns of G(-s*z, s+y), retaining the sign (-1)^i for later.
        for j in range(r+1):
            out.append(tuple(s**i * sum(comb(k,j)*s**(k-j)*p[k]
                                         for k in range(j,r+1)) for i,p in enumerate(G)))
    return out

def constraints(r,start,symbolic):
    D = comb(r,2)+1+r+r//2 if symbolic else 0
    values = [columns(r,s) for s in range(start,start+D+1+int(symbolic))]
    C = {}
    for j in range(2*(r+1)):
        v = [M[j] for M in values]
        for k in range(D+1+int(symbolic)):
            a = v[0]
            strict = k==0 and j%(r+1) in (0,r)
            g = gcd(*a)
            if k>D:
                assert not g
            elif not g:
                assert not strict
            else:
                p = tuple(z//g for z in a)
                C[p] = C.get(p,False) or strict
            v = [tuple(y-x for x,y in zip(A,B)) for A,B in zip(v,v[1:])]
    return C

def certificate(C,r):
    d = r//2
    for p,strict in C.items():
        assert min(p[0],p[-1]) >= int(strict)
    # Choose increasing positive cut magnitudes; test all constraints in
    # the binomial basis in s-start and the power basis in q-s.
    cand = sorted({Fraction(m,256)*2**e for e in range(5) for m in range(1,513)})
    cuts = []
    for z in cand:
        a,b = z.numerator,z.denominator
        weights = [(-a)**i*b**(d-i) for i in range(d+1)]
        sign = (-1)**(1+len(cuts))
        if all(sign*sum(v*w for v,w in zip(p,weights)) >= int(strict)
               for p,strict in C.items()):
            cuts.append(z)
            if len(cuts)==d-1:
                return tuple(cuts)
    return None

for r in (4,6,8):
    for s0 in (2,3,4,6,8,12,16,24,32,48,64,96,128,256):
        C = constraints(r,s0,True)
        cuts = certificate(C,r)
        if cuts:
            print("rank",r,"symbolic from",s0,"cuts t=-s times",list(map(str,cuts)),
                  "degree bound",comb(r,2)+1+r+r//2,
                  "distinct primitive coefficient constraints",len(C),
                  "strict",sum(C.values()),flush=True)
            small = {}
            for s in range(2,s0):
                V = certificate(constraints(r,s,False),r)
                small[s] = None if V is None else [str(-s*z) for z in V]
            print("exact smaller-field cuts",small,flush=True)
            break
    else:
        print("rank",r,"no universal certificate on this grid",flush=True)
```
