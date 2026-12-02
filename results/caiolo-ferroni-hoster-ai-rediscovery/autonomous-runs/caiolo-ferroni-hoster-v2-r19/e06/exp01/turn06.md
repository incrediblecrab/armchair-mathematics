```python
from functools import lru_cache
from itertools import product
from fractions import Fraction
from math import comb, factorial
from time import monotonic
import numpy as np

# Can common exact separators exclude *arbitrary* successive planar layers?
# Gamma is separately affine in the profile of each layer. Test every vertex
# of the seven-vertex outer polytope from turn 5, not just realizable triples.
start = monotonic()
seeds = ("Z", 0, 1, 2, "all")

def experiment(ell):
    K = 3*ell+2
    words = list(product(range(7), repeat=ell))
    flags = [(1,), (2,), (3,), (1,2), (1,3), (2,3), (1,2,3)]
    def rank(s):
        return 3*ell+(0 if s=="Z" else 2)

    def coefficients(v):
        a = [0]*len(v)
        fall = [1]
        for j in range(len(a)):
            c,rem = divmod(v[0],factorial(j))
            assert rem == 0
            for i,b in enumerate(fall):
                a[i] += c*b
            fall = [b-j*c for b,c in zip([0]+fall,fall+[0])]
            v = [b-a for a,b in zip(v,v[1:])]
        return tuple(a)

    @lru_cache(maxsize=88)
    def data(q):
        N = q*q+q+1
        # (positive denominator, scaled n, scaled L, scaled I).
        V = [(1,3,3,6), (1,N,N,3*q*(q+1)), (1,N,N,(q+1)*N),
             (1,q+2,q+2,(q+1)*(q+2)), (2,N+3,2*N,4*N),
             (q+1,2*N,(q+1)*N,2*(q+1)*N),
             (2,2*(q+2),(q+1)*(q+2),2*(q+1)*(q+2))]
        ga = [[1]]
        for m in range(1,K+1):
            ga.append([1]+[ga[m-1][a-1]+q**a*ga[m-1][a] for a in range(1,m)]+[1])
        g = [[[ga[t][a]*q**(e*(t-a)) for a in range(t+1)]
              for t in range(K-2)] for e in range(4)]
        out = {s:[[] for w in words] for s in seeds}
        for z in range((K-1)//2+1):
            u = [1,1]
            for m in range(2,K+1):
                u.append(u[-1]-z*u[-2])
            Q = [(-1)**m*v for m,v in enumerate(u)]
            G = {}
            for J in flags:
                e = J[-1]
                row = []
                for t in range(K-2):
                    v = -Q[t+e] if len(J)==1 else 0
                    v -= sum(g[e][t][a]*row[a]*Q[t-a] for a in range(t))
                    if len(J)>1:
                        h = J[-2]
                        v -= sum(g[h][t][a]*G[J[:-1]][a]*Q[t-a+e-h]
                                 for a in range(t+1))
                    row.append(v)
                G[J] = row
            mats = []
            for den,n,L,I in V:
                B = [[0]*(K-2) for _ in range(4)]
                for J,c in zip(flags,(n,L,den,I,n,L,I)):
                    for t,v in enumerate(G[J]):
                        B[J[-1]][t] += c*v
                M = []
                for m in range(K-2):
                    row = [0]*(m+4)
                    row[-1] = den
                    for e in (1,2,3):
                        for t in range(m+1):
                            row[m+3-t-e] += g[e][m][t]*B[e][t]
                    M.append(row)
                mats.append(M)
            states = [[0]+[(-1)**(m+1)*u[m-1] for m in range(1,K+1)]]
            for j in range(ell):
                states = [[sum(a*b for a,b in zip(row,h)) for row in M[:len(h)-3]]
                          for M in mats for h in states]
            for i,(h0,h1,h2) in enumerate(states):
                vals = (h0,h2,h2+h1,h2+2*h1+(1+z)*h0,
                        h2+(q+1)*h1+(q+z)*h0)
                for s,v in zip(seeds,vals):
                    if z<=(rank(s)-1)//2:
                        out[s][i].append(v)
        return {s:[coefficients(v) for v in rows] for s,rows in out.items()}

    @lru_cache(None)
    def gap(q,group):
        d = (rank(group[0])-1)//2
        lo,hi = [0.]*(d-1),[float("inf")]*(d-1)
        for s in group:
            for a in data(q)[s]:
                c = [v*q**i for i,v in enumerate(a)]
                m = max(abs(v) for v in c)
                if c[-1]<=0 or c[0]<=0:
                    return None
                roots = np.roots([v/m for v in reversed(c)])
                if any(v.real>=0 or abs(v.imag)>1e-7*abs(v.real) for v in roots):
                    return None
                rr = sorted(-v.real*q for v in roots)
                lo = list(map(max,lo,rr[:-1]))
                hi = list(map(min,hi,rr[1:]))
        return tuple(zip(lo,hi))

    def candidates(qs,group,i):
        for j in (1,0,2):
            lo = max(gap(q,group)[i-1][0]/q**j for q in qs)
            hi = min(gap(q,group)[i-1][1]/q**j for q in qs)
            if not (0<lo<hi):
                continue
            seen = set()
            for v in ((lo*hi)**0.5,(lo+hi)/2,(lo+2*hi)/3,(2*lo+hi)/3):
                for b in (6,20,100,10000,1<<22):
                    f = Fraction(float(v)).limit_denominator(b)
                    if lo<float(f)<hi and f not in seen:
                        seen.add(f)
                        yield j,f

    def signvalue(a,p,b):
        v,B = a[-1],1
        for c in reversed(a[:-1]):
            B *= b
            v = c*B-p*v
        return v

    def check(group,i,j,f,q0,infinite):
        r = rank(group[0])
        # Each formal flag-count summand is bounded by the corresponding
        # ambient flag count: all seven projected flag counts lie between
        # zero and those of PG(2,q). Clearing denominators adds at most ell.
        D = comb(r,2)+ell+j*((r-1)//2)
        qs = list(range(q0,q0+(D+1 if infinite else 1)))
        tables = [data(q) for q in qs]
        pp = [f.numerator*q**j for q in qs]
        for s in group:
            for k in range(len(words)):
                vals = [(-1)**i*signvalue(T[s][k],p,f.denominator)
                        for T,p in zip(tables,pp)]
                if vals[0]<=0:
                    return False
                if infinite:
                    while len(vals)>1:
                        vals = [b-a for a,b in zip(vals,vals[1:])]
                        if vals[0]<0:
                            return False
        return True

    def cuts(q0,group,infinite):
        qs = (q0,2*q0,256,1<<18) if infinite else (q0,)
        if any(gap(q,group) is None for q in qs):
            return None
        chosen = []
        for i in range(1,(rank(group[0])-1)//2):
            for j,f in candidates(qs,group,i):
                if chosen:
                    k,g = chosen[-1]
                    if (infinite and j<k) or g*q0**k>=f*q0**j:
                        continue
                if check(group,i,j,f,q0,infinite):
                    chosen.append((j,f))
                    break
            else:
                return None
        return chosen

    if ell==1:
        assert data(2)["Z"][0] == (1,2)
    for group in (("Z",),(0,1,2,"all")):
        print("layers",ell,"rank",rank(group[0]),"vertex words",len(words),
              "seed group",group,flush=True)
        for q in (2,3,8,256):
            gg = gap(q,group)
            print("  q",q,"candidate common gaps divided by q:",
                  None if gg is None else [(round(x/q,5),round(y/q,5)) for x,y in gg],
                  flush=True)
        for q0 in (2,3,4,6,8,12,16,24,32,48,64):
            if monotonic()-start>255:
                return
            cert = cuts(q0,group,True)
            if cert is not None:
                low = {q:cuts(q,group,False) for q in range(2,q0)}
                print("  EXACT all integers q >=",q0,"cuts (j,f) mean -f*q^j:",cert,
                      "smaller integers not covered by vertex test:",
                      [q for q,C in low.items() if C is None],flush=True)
                break
        else:
            print("  no uniform certificate by these common cuts; not a counterexample",
                  flush=True)
    data.cache_clear()

for ell in (1,2,3):
    if monotonic()-start<250:
        experiment(ell)
print("elapsed",round(monotonic()-start,1),flush=True)
```
