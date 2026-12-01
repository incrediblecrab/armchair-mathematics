```python
from math import comb, floor, gcd
from fractions import Fraction
from collections import Counter
import numpy as np

# Insert m empty layers immediately before the final layer: n=r+m,
# A=B union {n}, with arbitrary B subset [r-1]. Split each partial flag
# according to the projection of its largest proper member onto the inserted
# F_q^m. For fixed projection dimension b its count is [m choose b]_q
# times the count for a fixed b-space, independent of m. The empty flag
# has b=0. This decomposition carries through beta and gamma by linearity.
# Test whether the resulting coefficient polynomials share exact separators.

def weights(r,q):
    R = r-1
    m = R//2
    D = comb(r,2)+R*R
    shift = D*q.bit_length()+3*r+8
    Z = 1 << shift
    mask = Z-1
    P = [1,1]
    for k in range(2,r+1):
        P.append(P[-1]-Z*P[-2])
    # Box of length l+1 equals (1+x)^l P_l(x/(1+x)^2).
    Q = [[1]]
    pw = [q**i for i in range(2*r)]
    for j in range(1,2*r):
        Q.append([1]+[Q[-1][i-1]+pw[i]*Q[-1][i] for i in range(1,j)]+[1])
    def matrices(j):
        return [[((-1)**(k-d+1)*P[k-d]*pw[j-k]*Q[j-1-d][k-1-d],
                  (-1)**(k-d+1)*P[k-d]*Q[j-d][k-d]) for d in range(k)]
                for k in range(min(R,j)+1)]
    C = [[1]+[0]*R]
    for j in range(1,r):
        mats = matrices(j)
        for t in range(1<<(j-1)):
            a = C[t]
            b = [0]*r
            for k in range(1,j+1):
                b[k] = sum(u*a[d]+v*b[d] for d,(u,v) in enumerate(mats[k]))
            C.append([x+y for x,y in zip(a,b)])
    field_weights = []
    for b in range(r):
        mats = matrices(r+b)
        w = [(-1)**(r-d+1)*P[r-d-1] for d in range(r)]
        z = w.copy()
        for k in range(R,0,-1):
            for d,(u,v) in enumerate(mats[k]):
                w[d] += u*z[k]
                z[d] += v*z[k]
        for c,h in enumerate(field_weights):
            for d in range(r):
                w[d] -= Q[b][c]*h[d]
        field_weights.append(w)
    result = []
    for a in C:
        for w in field_weights:
            v = sum(x*y for x,y in zip(a,w))
            g = []
            for i in range(m+1):
                t = v & mask
                if t >= Z//2:
                    t -= Z
                g.append(t)
                v = (v-t) >> shift
            assert v == 0
            result.append(tuple(g))
    return result

def field(q):
    p = next(p for p in range(2,q+1) if q%p==0)
    while q%p==0:
        q//=p
    return q==1

def hom(g,t):
    a,b = -t.numerator,t.denominator
    v,p = g[-1],1
    for c in reversed(g[:-1]):
        p *= b
        v = a*v+c*p
    return v

def between(a,b):
    lo,hi = a+(b-a)/4, b-(b-a)/4
    d = 1
    while floor(lo*d)+1 >= hi*d:
        d *= 2
    return Fraction(floor(lo*d)+1,d)

large = {5:["3/2"],6:["5/8"],7:["1/2","3"],8:["13/32","1"],
         9:["11/32","3/4","4"],10:["21/64","9/16","3/2"]}
large = {r:list(map(Fraction,v)) for r,v in large.items()}
counts = Counter()
misses = []
for r in range(5,11):
    for q in [q for q in range(2,64) if field(q)]+[64]:
        gs = weights(r,q)
        if (r,q)==(10,5):
            # b=0 is the actual rank-r matroid with no inserted layers.
            assert gs[5*r] == (21610248236216640000000000000000,
                                54139872867237031881884305309600,
                                41788391204874825326077994488884,
                                10711360049869762746372590579539,
                                637539398673044670980892699602)
        if (r,q)==(10,2):
            assert tuple(sum(gs[5*r+b][i] for b in (0,1))
                         for i in range(5)) == (10465918298357760,180704106839239828,
                         775696514889052777,894197317657483208,197977699624260619)
        if any(min(g)<=0 for g in gs):
            idx = next(i for i,g in enumerate(gs) if min(g)<=0)
            misses.append((r,q,"coefficient",divmod(idx,r),gs[idx]))
            continue
        if q==64:
            seps = large[r]
        else:
            roots = []
            for g in gs:
                roots.append(np.roots([c*(-q)**i/g[0] for i,c in reversed(list(enumerate(g)))]))
            roots = np.array(roots)
            if np.max(np.abs(roots.imag))>1.e-8:
                misses.append((r,q,"nonreal numerical proposal"))
                continue
            roots = np.sort(roots.real,axis=1)
            lo,hi = roots.max(axis=0)[:-1], roots.min(axis=0)[1:]
            if not all(lo<hi):
                misses.append((r,q,"no common separator proposal",list(zip(lo,hi))))
                continue
            seps = [between(a,b) for a,b in zip(lo,hi)]
        if any((-1)**j*hom(g,q*t)<=0 for g in gs for j,t in enumerate(seps,1)):
            misses.append((r,q,"sign",list(map(str,seps))))
            continue
        counts[r] += len(gs)
        if q in (2,64):
            print("rank",r,"q",q,"common t for all B,b, evaluating at -q*t:",
                  list(map(str,seps)),flush=True)
    print("finished rank",r,"certified weight tests",counts[r],
          "cumulative misses",len(misses),flush=True)
print("totals",sum(counts.values()),"misses",len(misses),misses[:16])
```
