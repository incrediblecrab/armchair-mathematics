```python
from math import comb, cos, pi, floor
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np

# Bound the contribution of ALL unknown early layers at once. Fix the last
# L layers and first delete every earlier layer. An additional surviving
# nonempty flag of ranks T must have its smallest flat inside V_(n-L).
# This remains necessary after conditioning on the projection of its largest
# member onto a fixed b-space in the first n-r coordinates being surjective.
# For G(-u), every flag term at T has known sign (-1)^(r-1-|T|):
# its unsigned multiplier is the independence polynomial of [r-2]\T at u.

@cache
def shapes(r):
    R, m = r-1, (r-1)//2
    stable = [s for s in range(1<<(R-1)) if not (s & (s<<1))]
    a = []
    for T in range(1,1<<R):
        ranks = [j+1 for j in range(R) if T>>j&1]
        w = [0]*(m+1)
        for s in stable:
            if not s&T:
                w[s.bit_count()] += 1
        a.append((ranks[0],ranks[-1],tuple(zip(ranks,ranks[1:])),
                  (R-len(ranks))%2,tuple(enumerate(w))))
    return a

def hulls(r,q,L):
    R,m = r-1,(r-1)//2
    N = 2*r-1
    pw = [q**i for i in range(N+1)]
    Q = [[1]]
    for j in range(1,N+1):
        Q.append([1]+[Q[-1][i-1]+pw[i]*Q[-1][i] for i in range(1,j)]+[1])
    shift = (comb(r,2)+R*R)*q.bit_length()+6*r+16
    Z = 1<<shift
    P = [1,1]
    for j in range(2,r+1):
        P.append(P[-1]-Z*P[-2])
    f = [(-1)**(r-d+1)*P[r-d-1] for d in range(r)]
    mats = {}
    for j in range(r-L+1,N+1):
        mats[j] = [[((-1)**(k-d+1)*P[k-d]*pw[j-k]*Q[j-1-d][k-1-d],
                     (-1)**(k-d+1)*P[k-d]*Q[j-d][k-d]) for d in range(k)]
                   for k in range(min(j,R)+1)]
    inner = []
    for a,k,edges,p,w in shapes(r):
        # Number of flags between fixed smallest and largest subspace.
        v = 1
        for d,e in edges[:-1]:
            v *= Q[k-d][e-d]
        inner.append((a,k,p,[(i,v*c) for i,c in w if c]))

    packed, errs, result = [],[],[]
    for b in range(r):
        n = r+b
        vals = [[1]+[0]*R]
        for j in range(n-L+1,n+1):
            nxt = [] if j==n else list(vals)
            for x in vals:
                y = [0]*r
                for k in range(1,len(mats[j])):
                    y[k] = sum(v*x[d]+w*y[d] for d,(v,w) in enumerate(mats[j][k]))
                nxt.append([p+c for p,c in zip(x,y)])
            vals = nxt
        g0 = [sum(a*b for a,b in zip(x,f)) for x in vals]
        u = [[0]*(m+1) for _ in range(2)]
        base = {(a,k):Q[n-L][a]*Q[n-a][k-a] if a<=n-L else 0
                for k in range(1,r) for a in range(1,k+1)}
        for a,k,p,w in inner:
            v = base[a,k]
            for i,c in w:
                u[p][i] += v*c
        # Gaussian inversion here is on COUNTS of explicitly defined flag
        # classes; inequalities are used only after imposing full projection.
        for c in range(b):
            mult = Q[b][c]
            g0 = [x-mult*y for x,y in zip(g0,packed[c])]
            for p in (0,1):
                u[p] = [x-mult*y for x,y in zip(u[p],errs[c][p])]
        assert min(u[0]+u[1])>=0
        packed.append(g0)
        errs.append(u)
        for mask,v in enumerate(g0):
            g = []
            for i in range(m+1):
                t = ((v+Z//2)&(Z-1))-Z//2
                g.append(t)
                v = (v-t)>>shift
            assert not v
            # At large/small u, the error need only be subtracted for
            # flags contributing against the target sign.
            lo = [tuple((-1)**(p+i)*x-y for i,(x,y) in enumerate(zip(g,u[1-p])))
                  for p in (0,1)]
            result.append((b,mask,g,lo))
    return result

def ration(a,b):
    lo,hi = a+(b-a)*0.4,b-(b-a)*0.4
    d = 1
    while floor(lo*d)+1 >= hi*d:
        d *= 2
    return Fraction(floor(lo*d)+1,d)

def proposals(gs,r,q):
    roots = np.array([np.roots([c*(-q)**i/g[0] for i,c in reversed(list(enumerate(g)))])
                      for _,_,g,_ in gs])
    if max(abs(roots.imag).flatten())>1e-8:
        return None
    roots = np.sort(roots.real,axis=1)
    lo,hi = roots.max(axis=0)[:-1], roots.min(axis=0)[1:]
    return [ration(x,y) for x,y in zip(lo,hi)] if all(lo<hi) else None

def evals(gs,ts,r,q):
    m = (r-1)//2
    probes = [[(q*t.numerator)**i*t.denominator**(m-i) for i in range(m+1)]
              for t in ts]
    return [[h[0][0]]+
            [sum(x*y for x,y in zip(h[j%2],p)) for j,p in enumerate(probes,1)]+
            [h[m%2][-1]*q**m] for b,mask,g,h in gs]

def pp(q):
    p = next(p for p in range(2,q+1) if q%p==0)
    while q%p==0:
        q//=p
    return q==1

anchor = 64
for r in (8,9,10,11,12):
    R,m = r-1,(r-1)//2
    L = 3
    ts0 = [0.25/cos(pi*i/r)**2 for i in range(1,m+1)]
    ts = [ration(x,y) for x,y in zip(ts0,ts0[1:])]
    # Use the already certified large-q separators through rank 10.
    if r in (8,9,10):
        ts = list(map(Fraction,{8:["13/32","1"],9:["11/32","3/4","4"],
                                10:["21/64","9/16","3/2"]}[r]))
    Dmax = comb(r,2)+R*R
    vals = [evals(hulls(r,q,L),ts,r,q) for q in range(anchor,anchor+Dmax+2)]
    signs = Counter()
    first = None
    for b in range(r):
        D = comb(r,2)+R*b
        for mask in range(1<<(L-1)):
            k = (b<<(L-1))+mask
            for j in range(m+1):
                a = [v[k][j] for v in vals[:D+2]]
                for i in range(D+1):
                    s = (a[0]>0)-(a[0]<0)
                    signs[s] += 1
                    if s<=0 and first is None:
                        first = (b,mask,j,i,a[0])
                    a = [y-x for x,y in zip(a,a[1:])]
                assert a==[0],(r,b,mask,j,a)
    print("r",r,"L",L,"q>=64 separators",list(map(str,ts)),
          "Newton signs",sorted(signs.items()),"first nonpositive",first,flush=True)

    unresolved = []
    passed = Counter()
    for q in filter(pp,range(2,64)):
        for Lsmall in (2,3,4,5,6):
            gs = hulls(r,q,Lsmall)
            st = proposals(gs,r,q)
            if st is not None and min(min(v) for v in evals(gs,st,r,q))>0:
                passed[Lsmall]+=1
                break
        else:
            unresolved.append(q)
    print("r",r,"small fields certified for all n,A by tail length",dict(passed),
          "remaining field sizes",unresolved,flush=True)
```
