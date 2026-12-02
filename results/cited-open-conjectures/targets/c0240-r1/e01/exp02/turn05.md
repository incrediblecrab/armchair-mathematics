```python
from itertools import combinations
from functools import reduce
from math import gcd
from operator import and_
from collections import Counter
import time
import numpy as np

V = tuple(range(7))
L = tuple((i, (i+1)%7, (i+3)%7) for i in V)
groups = (L, tuple(tuple(j for j in V if j not in uv)
                   for uv in combinations(V,2)),
          tuple(tuple(j for j in V if j != u) for u in V), (V,))

def rot(x,t,n):
    return ((x << t) & ((1 << n)-1)) | (x >> (n-t))

def cert(n,D,t):
    A = [rot(D,s,n) for s in t]
    def f(I):
        return 1 << reduce(and_,(A[j] for j in I)).bit_count()
    blocks = [[f(I) for I in G] for G in groups]
    N = sum(c*sum(b) for c,b in zip((1,-1,3,-6),blocks))
    C = [reduce(and_,(A[j] for j in I)) for I in L]
    assert N == sum((-1)**(r+1) * (1 << reduce(and_,z).bit_count())
                    for r in range(1,8) for z in combinations(C,r))
    runs = [(i,next(k for k in range(1,n) if not (D>>((i+k)%n))&1))
            for i in range(n) if (D>>i)&1 and not (D>>((i-1)%n))&1]
    return dict(n=n,D_runs_start_length=runs,t=t,terms=blocks,N=N,target=1<<D.bit_count())

seed = cert(7,81,V)
assert seed["N"] == seed["target"] == 8
print("seed",seed,flush=True)

# Search all seven-distinct-effective-translate cases via two intersecting
# lines, not just a single nearly maximal branch. Write M=2^|D|. If the
# largest line has size M/4, another line must have size >=M/4: otherwise
# the sum is <=M, before even subtracting the six duplicate empty sets.
# If the largest is M/2, another must have size >=M/8. Normalize their
# shared witness to offset 0. The four other points on these lines form
# unordered pairs (a,b), (c,e). The remaining two offsets x,y are ordered;
# interchanging them covers both ways to complete the Fano plane.
def sweep(n,D,st):
    R = [rot(D,j,n) for j in range(n)]
    if len(set(R)) < n:
        # Project onto transversals of the period fibers. Each section is
        # a Fano family on the period quotient, of order <=18 for n<=36.
        st["periodic"] += 1
        return
    d = D.bit_count()
    M = 1 << d
    near = [j for j in range(1,n) if (D & R[j]).bit_count() >= d-3]
    cheap, other = [], []
    for a,b in combinations(near,2):
        loss = d - (D & R[a] & R[b]).bit_count()
        if loss <= 3:
            other.append((loss,a,b))
            if loss <= 2:
                cheap.append((loss,a,b))
    anchors = [(a,b,c,e) for p,a,b in cheap for q,c,e in other
               if (p,a,b)<(q,c,e) and q <= 4-p and a not in (c,e) and b not in (c,e)]
    if not anchors:
        return
    st["D_with_two_anchors"] += 1
    st["anchor_charts"] += len(anchors)
    X = np.arange(n)
    F = np.array([[1 << (D&r&s).bit_count() for s in R] for r in R],dtype=np.int64)
    xy_gcd = np.gcd(X[:,None],X)
    for start in range(0,len(anchors),128):
        a,b,c,e = np.asarray(anchors[start:start+128]).T
        def triple(i,j):
            return F[((j-i)%n)[:,None], (X-i[:,None])%n]
        ux = triple(a,c)+triple(b,e)
        uy = triple(a,e)+triple(b,c)
        bad = ((X==0) | (X==a[:,None]) | (X==b[:,None])
               | (X==c[:,None]) | (X==e[:,None]))
        ux[bad] = uy[bad] = -16*M
        upper = ((F[a,b]+F[c,e])[:,None,None] + ux[:,:,None] + uy[:,None,:] + F - 6)
        i,x,y = np.nonzero(upper >= M)
        if not len(i):
            continue
        g = np.gcd(np.gcd(n,np.gcd(a,b)),np.gcd(c,e))
        ok = (x!=y) & (np.gcd(g[i],xy_gcd[x,y])==1)
        # Proper offset subgroups have order <=18, covered on turn 3.
        i,x,y = i[ok],x[ok],y[ok]
        st["exact_chart_evaluations"] += len(i)
        for ii,xx,yy in zip(i,x,y):
            t = (0,int(a[ii]),int(xx),int(b[ii]),int(c[ii]),int(e[ii]),int(yy))
            A = [R[j] for j in t]
            def fs(G):
                return sum(1 << reduce(and_,(A[j] for j in I)).bit_count() for I in G)
            N = fs(groups[0])-fs(groups[1])+3*fs(groups[2])-6*fs(groups[3])
            if N > M:
                out = cert(n,D,t)
                assert out["N"] == N > out["target"]
                print("COUNTEREXAMPLE",out,flush=True)
                raise SystemExit
            if N == M:
                if not st["tie_charts"]:
                    print("first tie in this order",cert(n,D,t),flush=True)
                st["tie_charts"] += 1

st = Counter()
sweep(7,81,st)
assert st["tie_charts"] > 0
print("anchor-chart seed regression",dict(st),flush=True)

def complements(n):
    units = [u for u in range(1,n) if gcd(u,n)==1]
    byte_image = [[[sum(1 << (((8*k+i)*u)%n) for i in range(8) if z>>i&1)
                    for z in range(256)] for k in range((n+7)//8)] for u in units]
    seen = set()
    for r in (1,2,3):
        for ends in combinations(range(1,n),2*r-1):
            points = (0,)+ends
            D = sum((1<<v)-(1<<u) for u,v in zip(points[::2],points[1::2]))
            if D in seen or not 4 <= D.bit_count() <= n-4:
                continue
            chunks = D.to_bytes((n+7)//8,"little")
            for tab in byte_image:
                E = sum(tab[j][z] for j,z in enumerate(chunks))
                cuts = E & ~rot(E,1,n)
                if cuts.bit_count() > 3:
                    continue
                while cuts:
                    bit = cuts & -cuts
                    seen.add(rot(E, n-(bit.bit_length()-1), n))
                    cuts -= bit
            # One-run representatives include every affine image of an
            # interval; their complements satisfy the known interval bound.
            if r != 1:
                yield D

begin = time.monotonic()
for n in (20,21,22,24,25,26,27,28,30,32,33,34,35,36):
    st = Counter()
    for D in complements(n):
        if time.monotonic()-begin > 262:
            print("partial order",n,dict(st),flush=True)
            raise SystemExit
        st["non_AP_orbits"] += 1
        sweep(n,D,st)
    print("completed composite order",n,dict(st),flush=True)
```
