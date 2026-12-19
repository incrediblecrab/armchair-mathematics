```python
from fractions import Fraction
from math import factorial
from time import monotonic
import numpy as np

def extension(lam, mu, e, h):
    s = lam[0] + e
    return (tuple(range(s+h, s, -1)) + (s, s-1) + lam[2:],
            tuple(range(s+h-2, s-2, -1)) + mu)

def binary(lam, mu):
    counts = {lam[0]+1: 1}
    for r, hi in enumerate(lam):
        lo = mu[r] if r < len(mu) else 0
        counts = {v: sum(n for u,n in counts.items() if v == 0 or u > v)
                  for v in range(lo, hi+1)}
    return sum(counts.values())

def core(lam, mu, N):
    cells = [(r,c) for r,x in enumerate(lam)
             for c in range(r+(mu[r] if r<len(mu) else 0), r+x)]
    pos = {p:i for i,p in enumerate(cells)}
    I = [0]
    for k,(r,c) in enumerate(cells):
        req = sum(1<<pos[p] for p in ((r-1,c),(r,c-1)) if p in pos)
        I += [x | 1<<k for x in I if x & req == req]
    I.sort()
    U,V = (1<<pos[r,lam[0]-1] for r in (0,1))
    J = [x for x in I if x & U]
    K = [x for x in J if x & V]
    def edges(states):
        idx = {x:i for i,x in enumerate(states)}
        out = []
        for k in range(len(cells)):
            pairs = [(idx[x],idx[x|1<<k]) for x in states
                     if not x & (1<<k) and (x|1<<k) in idx]
            if pairs:
                out.append(np.asarray(pairs).T)
        return out
    E,F,G = map(edges,(I,J,K))
    ij = [I.index(x) for x in J]
    jk = [J.index(x) for x in K]
    A = np.empty((N,len(J)),object)
    x = np.zeros(len(I),object)
    x[0] = 1
    for i in range(N):
        for a,b in E:
            x[b] += x[a]
        A[i] = x[ij]
    L = []
    for d in range(N):
        L.append(A[:,jk].copy())
        A = A[:-1]
        for a,b in F:
            A[:,b] += A[:,a]
    B = np.empty((N,len(K)),object)
    x = np.zeros(len(K),object)
    x[-1] = 1
    for r in range(N):
        B[r] = x
        for a,b in reversed(G):
            x[a] += x[b]
    return L,B

def coefficients(values,n):
    c = []
    while values:
        c.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    assert c.pop() == 0 and len(c)==n+1 and c[0]==0 and all(c[1:])
    p, scale = [c[n]], 1
    for k in range(n-1,-1,-1):
        scale *= k+1
        p = [scale*c[k]-k*p[0]] + [x-k*y for x,y in zip(p,p[1:])] + [p[-1]]
    assert p[0]==0 and sum(p)==scale==factorial(n)
    return c,p,Fraction(p[1],scale)

arms = [(2,2),(2,16),(16,2),(2,32),(32,2),(4,24),(24,4),
        (8,8),(12,12),(16,16),(8,20),(20,8)]
def test(lam,mu):
    m = sum(lam)-sum(mu)
    deg = {(e,h):m+2*(e+h) for e,h in arms}
    N = max(deg.values())+1
    L,B = core(lam,mu,N)
    w = np.triu(np.ones((N,N),object))
    weights = {}
    for h in range(1,max(h for e,h in arms)+1):
        w = np.triu(w.cumsum(0).cumsum(1))
        if any(j==h for _,j in arms):
            weights[h] = w
    vals = {key:[0] for key in arms}
    for t in range(1,N+1):
        f = np.zeros((t,t),object)
        for d in range(t):
            i = np.arange(t-d)
            f[i,i+d] = (L[d][:t-d]*B[t-1-d-i]).sum(axis=1)
        u,v = np.triu_indices(t)
        active = [(e,h) for e,h in arms if t<=deg[e,h]+1]
        for e in range(2,max(i for i,j in active)+1):
            hs = [j for i,j in active if i==e]
            if hs:
                # The last two top entries are u,v. Sum over the old
                # bottom z and new bottom w with z<=w and v<=w.
                turn = f.cumsum(1)[:,::-1].cumsum(1)[:,::-1][u,v]
                for h in hs:
                    vals[e,h].append(int(turn @ weights[h][u,v]))
            f = np.triu(f.cumsum(0).cumsum(1))
    slopes = {}
    for key in arms:
        la,mm = extension(lam,mu,*key)
        n = deg[key]
        assert sum(la)-sum(mm)==n and vals[key][2]==binary(la,mm)
        c,p,s = coefficients(vals[key],n)
        slopes[key] = s
        if min(p)<0:
            print("CANDIDATE",la,mm,"negative",[(i,Fraction(a,factorial(n)))
                  for i,a in enumerate(p) if a<0],"c",c,flush=True)
            return False
    print("CORE",lam,mu,"cases",len(arms),"positive-or-zero coefficients checked",
          sum(deg.values()),"slopes",[(k,str(slopes[k])) for k in
          ((2,2),(2,32),(32,2),(16,16))],"minimum",min(slopes.items(),key=lambda z:z[1]),
          flush=True)
    return True

start = monotonic()
for lam,mu in [((5,4,2,1),(2,)), ((8,7,5,4,2,1),(5,4,2)),
               ((9,8,7,5,4,2,1),(7,5,3,2)), ((9,8,6,5,3,2,1),(6,4,3,1))]:
    if not test(lam,mu) or monotonic()-start>160:
        break
print("seconds",round(monotonic()-start,1),flush=True)
```
