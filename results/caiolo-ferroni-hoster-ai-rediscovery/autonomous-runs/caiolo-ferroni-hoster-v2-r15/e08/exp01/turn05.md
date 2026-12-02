```python
from math import comb, gcd, isqrt
from fractions import Fraction
from functools import reduce
from time import monotonic
import numpy as np

# Push the all-n hull certificate to higher ranks. Evaluate gamma polynomials
# at a large power of two during finite differencing. The digit bound below
# is for the true integer coefficients, not an assumption about their signs.
def higher_rank(r):
    start = monotonic()
    d, D = (r-1)//2, 2*r-2
    # On the interpolation triangle n <= 3r. By the flag formula, a gamma
    # coefficient counts a subset of maximal chains, of which there are
    # at most n^r. A vertex is m*U+N*(single-U), with m,N <= 2^(3r).
    # Taking <=D differences thus bounds every digit by 3*2^(5r)*(3r)^r.
    w = r*(5+(3*r).bit_length())+5
    Q = 1 << w
    def unpack(v):
        p = []
        for _ in range(d+1):
            a = (v+Q//2) % Q-Q//2
            p.append(a)
            v = (v-a)//Q
        assert v == 0
        return tuple(p)

    C = [[comb(n,i) for i in range(n+1)]+[0]*max(0,r-n)
         for n in range(3*r+1)]
    def factor(k,m):
        return sum(((-1)**(k+1+j)*comb(m-j,j)) << (w*j)
                   for j in range(m//2+1))
    A = [0]+[factor(k,k) for k in range(1,r+1)]
    H = [0]+[factor(k,k-1) for k in range(1,r+1)]
    B = [1]
    for k in range(1,r):
        B.append(sum(C[k][i]*A[k-i]*B[i] for i in range(k)))
    AB = [[A[k-i]*B[i] for i in range(k)] for k in range(r+1)]
    HB = [H[r-i]*B[i] for i in range(r)]
    U = {n:sum(C[n][i]*HB[i] for i in range(r)) for n in range(r,3*r)}
    def diffs(xs):
        while xs:
            yield xs[0]
            xs = [b-a for a,b in zip(xs,xs[1:])]

    vectors = {}
    count = 0
    def record(v,strict):
        nonlocal count
        if not v:
            assert not strict
            return
        count += 1
        p = unpack(v)
        g = reduce(gcd,p,0)
        p = tuple(x//g for x in p)
        vectors[p] = strict or vectors.get(p,False)

    for i,v in enumerate(diffs([U[n] for n in range(r+1,2*r+1)])):
        record(v,i==0)
    for c in range(1,r):
        # sat[j][i] is the coefficient of binom(h,i) in the bottom-row
        # A^{-1} entry for U_{c,h} direct sum a free j-set.
        sat, rows = [],[]
        for j in range(r-c):
            sj = [sum(C[j][b]*AB[c+j][i+b] for b in range(j+1))+
                  sum(C[j][b]*A[j-b]*sat[b][i] for b in range(j))
                  for i in range(c)]
            sat.append(sj)
            rows.append([H[r-c-j]*v for v in sj]+[-HB[i+j] for i in range(c,r-j)])
        table = []
        for s in range(D+1):
            h = c+1+s
            dr = [sum(v*C[h][i] for i,v in enumerate(row)) for row in rows]
            vs = []
            for b in range(D+1-s):
                o = r-c+b
                n = h+o
                m = sum(C[h][i]*C[o][r-1-i] for i in range(c,r))
                delta = sum(C[o][j]*v for j,v in enumerate(dr))
                vs.append(m*U[n]+C[n][r-1]*delta)
            table.append(list(diffs(vs)))
        for j in range(D+1):
            for i,v in enumerate(diffs([table[s][j] for s in range(D+1-j)])):
                record(v,i==j==0)

    def evaluate(p,t):
        a,b = t.as_integer_ratio()
        y,k = p[-1],1
        for z in reversed(p[:-1]):
            k *= b
            y = y*a+z*k
        return y

    # Start with the uniform Newton base as a proposal; intersect its gaps
    # with those of rays that actually fail an exact cut sign. Missing
    # leading terms correspond to roots at -infinity for this proposal only.
    def roots(p):
        a = list(p)
        while a[-1]==0:
            a.pop()
        z = np.roots([float(v/max(map(abs,a))) for v in reversed(a)])
        if any(abs(v.imag)>1e-7*max(1e-300,abs(v.real)) for v in z):
            return None
        return [-float("inf")]*(d-len(z))+sorted(float(v.real) for v in z)
    u = unpack(U[r+1])
    z = roots(u)
    assert z is not None and all(x<0 for x in z)
    lo,hi = z[:-1],z[1:]
    def proposed(l,h):
        if not l<h<0:
            return None
        mid = Fraction(-(-l*-h)**0.5)
        for k in range(3,8*r):
            v = Fraction(round(mid*(1<<k)),1<<k)
            if l<float(v)<h:
                return v
        return mid

    ends = all(p[0]>=strict and p[-1]>=strict for p,strict in vectors.items())
    cuts = []
    trouble = None
    for i in range(d-1):
        sg = (-1)**(d-i-1)
        for _ in range(80):
            t = proposed(lo[i],hi[i])
            if t is None:
                trouble = (i,"no numerical proposal",lo[i],hi[i])
                break
            bad = next((p for p,strict in vectors.items() if sg*evaluate(p,t)<strict),None)
            if bad is None:
                cuts.append(t)
                break
            z = roots(bad)
            if z is None:
                trouble = (i,"Newton ray with nonreal numerical roots; not a matroid")
                break
            lo[i],hi[i] = max(lo[i],z[i]),min(hi[i],z[i+1])
        else:
            trouble = (i,"proposal limit")
        if trouble:
            break
    passed = ends and trouble is None and len(cuts)==d-1
    if passed:
        assert all(t<0 for t in cuts) and all(t<v for t,v in zip(cuts,cuts[1:]))
        assert all((-1)**(d-i-1)*evaluate(p,t)>=strict
                   for p,strict in vectors.items() for i,t in enumerate(cuts))
    print("r",r,"all n certified",passed,"nonzero/primitive",count,len(vectors),
          "endpoints",ends,"exact cuts",list(map(str,cuts)),"unresolved",trouble,
          "seconds",round(monotonic()-start,1),flush=True)

for r in (13,21,25,29,33):
    higher_rank(r)
```
