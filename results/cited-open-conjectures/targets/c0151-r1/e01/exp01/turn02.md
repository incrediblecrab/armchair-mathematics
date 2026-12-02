```python
from itertools import combinations, product
from fractions import Fraction
from math import prod, isqrt
from random import Random
import numpy as np
import sympy as sp

rng = Random(21388)
x = sp.Symbol("x")
S = 2**30

def canonical(a):
    a = tuple(a)
    return min(v[k:] + v[:k] for v in (a, a[::-1]) for k in range(5))

def setup(r):
    H = sp.zeros(6)
    H[0,0] = r-1
    for i in range(5):
        H[0,i+1], H[i+1,0] = 1,r
        H[i+1,1+(i+1)%5] = H[i+1,1+(i-1)%5] = 1
    terms = [[] for _ in range(7)]
    for k in range(1,7):
        for J in combinations(range(6),k):
            c = (-1)**k * int(H.extract(J,J).det())
            if c:
                terms[k].append((c,J))
    return terms

def certificate(r,b,a,terms):
    w = (b,)+a
    C = [1]+[sum(c*prod(w[i] for i in J) for c,J in terms[k]) for k in range(1,7)]
    M = np.zeros((6,6))
    M[0,0] = (r-1)*b
    for i in range(5):
        j = (i+1)%5
        M[0,i+1] = M[i+1,0] = np.sqrt(r*b*a[i])
        M[i+1,j+1] = M[j+1,i+1] = np.sqrt(a[i]*a[j])

    # Inertia is (3,3): C5 has inertia (3,2) and the symmetric
    # one-cell extension has Schur complement (r-1)-5*r/2 < 0.
    # Thus three disjoint positive sign brackets exhaust the positive roots.
    est = np.linalg.eigvalsh(M)[-3:]
    dc = [C[i]*S**i for i in range(1,7)]
    def val(h):
        y = 1
        for c in dc:
            y = y*h+c
        return y
    I = []
    for z in est:
        h = int(np.floor(S*z))
        for d in (1,8,64,512,4096,32768,262144):
            l,u = max(0,h-d),h+d+1
            v,w0 = val(l),val(u)
            if v == 0: l = u = l
            elif w0 == 0: l = u
            elif v*w0 >= 0: continue
            I.append((l,u))
            break
    if len(I)==3 and I[0][0]>0 and all(I[j][1]<I[j+1][0] for j in (0,1)):
        lo,hi = (Fraction(sum(z[k]**2 for z in I), S*S) for k in (0,1))
    else:
        f = sp.Poly.from_list(C,x)
        I = f.intervals(eps=sp.Rational(1,S), inf=0)
        assert sum(m for _,m in I) == 3
        lo,hi = (sum(m*Fraction(z[k])**2 for z,m in I) for k in (0,1))
    n = r*b+sum(a)
    return tuple((r+2)**2*z/(n*n)-(r+1)**2 for z in (lo,hi))

def cases():
    small = sorted({canonical(a) for a in product(range(1,6),repeat=5)})
    for b in (1,2,3,4,5):
        for a in small:
            yield 'grid',b,a
    for _ in range(1200):
        b = 2**rng.randint(2,16)
        def logint(top):
            k = rng.randint(0,top.bit_length()-1)
            return rng.randint(2**k,min(top,2**(k+1)-1))
        yield 'bulk',b,tuple(logint(8*b) for i in range(5))
    # Start with a balanced biclique. Split mass from each side into
    # its cycle clone. The missing clone-clone edge costs their product;
    # then insert the fifth cell and allow the two side totals to drift.
    for _ in range(2800):
        b = 2**rng.randint(4,16)
        u,v = (rng.choice((logint(b-1),rng.randint(1,b-1))) for j in (0,1))
        t = rng.choice((1,1,2,logint(b)))
        radius = max(2,isqrt(u*v)+t)
        d,e = (rng.choice((0,0,-1,1,rng.randint(-radius,radius))) for j in (0,1))
        a = (max(1,b-u+d),max(1,b-v+e),u,t,v)
        yield 'restoration',b,a

samples = list(cases())
for r in (1,2,3,5,12,64,256):
    terms = setup(r)
    best,upper,counts = {},{},{}
    for mode,b,a in samples:
        L,U = certificate(r,b,a,terms)
        counts[mode] = counts.get(mode,0)+1
        if mode not in best or L > best[mode][0]:
            best[mode] = (L,b,a)
        upper[mode] = max(U,upper.get(mode,U))
        if U >= 0:
            print("nonnegative or inconclusive:",r,b,a,L,U,flush=True)
            if L>0: raise SystemExit
    for mode,(L,b,a) in best.items():
        U = upper[mode]
        print("r",r,mode,"count",counts[mode],"best lower at",(b,a),
              "exact enclosure of max(D/n^2) in units 10^-12:",
              (L*10**12).__floor__(),(U*10**12).__ceil__(),flush=True)
```
