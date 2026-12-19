```python
from functools import cache, lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, comb
from time import monotonic
import numpy as np

start = monotonic()

def outers(s, n, cap):
    if n == 0:
        if s == 0:
            yield ()
        return
    for a in range(min(cap, s-n+1), (s+n-1)//n-1, -1):
        for tail in outers(s-a, n-1, a):
            yield (a,) + tail

def inners(nu, r=0, cap=None):
    if r == len(nu):
        yield ()
        return
    for a in range((nu[r] if cap is None else min(nu[r], cap)) + 1):
        for tail in inners(nu, r+1, a):
            yield (a,) + tail

@cache
def model(n):
    # Free coordinates: x[r,j] with j<r<n-1, zero-based.
    ij = [(r,j) for r in range(n-1) for j in range(r)]
    d = len(ij)
    I = np.eye(d+3*n, dtype=np.int64)
    lam, lengths, mu = (I[d+i*n:d+(i+1)*n] for i in range(3))
    X = np.zeros((n,n,len(I)), dtype=np.int64)
    for k,(r,j) in enumerate(ij):
        X[r,j] = I[k]
    for r in range(n-1):
        X[r,r] = lengths[r] - X[r].sum(axis=0)
    X[-1] = mu - X[:-1].sum(axis=0)
    F = [X[r,j] for r in range(n) for j in range(r+1)]
    for r in range(1,n):
        for j in range(r+1):
            F.append(lam[r-1] + X[r-1,:j].sum(axis=0)
                     - lam[r] - X[r,:j+1].sum(axis=0))
        for j in range(1,r+1):
            F.append(X[:r,j-1].sum(axis=0) - X[:r+1,j].sum(axis=0))
    return ij, X, np.array(F)

def fibers(lam, nu):
    n = len(nu)
    ij, _, _ = model(n)
    ix = {p:k for k,p in enumerate(ij)}
    cells = [(r,c) for r in range(n) for c in range(nu[r],lam[r],-1)]
    pos = {p:k for k,p in enumerate(cells)}
    steps = [(r,pos.get((r-1,c),-1),pos.get((r,c+1),-1),
              [ix.get((r,j),-1) for j in range(r+1)]) for r,c in cells]
    word = [0]*len(cells)
    used, u, out = [0]*n, [0]*len(ij), {}
    def rec(k):
        if k == len(steps):
            bucket = out.setdefault(tuple(used), [])
            if len(bucket) < 4:
                bucket.append(tuple(u))
            return
        r, above, right, idx = steps[k]
        lo = word[above]+1 if above >= 0 else 0
        hi = word[right] if right >= 0 else r
        for j in range(lo,hi+1):
            if j and used[j] >= used[j-1]:
                continue
            word[k] = j
            used[j] += 1
            t = idx[j]
            if t >= 0:
                u[t] += 1
            rec(k+1)
            if t >= 0:
                u[t] -= 1
            used[j] -= 1
    rec(0)
    return out

def primitive(v):
    g = gcd(*v) or 1
    return tuple(x//g for x in v)

def improving_ray(R):
    # Exact LP: maximize sum(R*y) with R*y>=0, y=y+ - y-,
    # y+,y->=0 and sum(y+ + y-)<=1. Origin is primal feasible.
    k = len(R[0])
    H = [[-x for x in w]+list(w) for w in R] + [[1]*(2*k)]
    m = len(H)
    g = list(map(sum, zip(*R)))
    tab = [h+[int(i==j) for j in range(m)]+[int(i==m-1)]
           for i,h in enumerate(H)]
    tab.append([-x for x in g]+g+[0]*(m+1))
    basis = list(range(2*k,2*k+m))
    while True:
        j = next((j for j,x in enumerate(tab[-1][:-1]) if x<0), None)
        if j is None:
            break
        r = min((i for i in range(m) if tab[i][j]>0),
                key=lambda i:(Fraction(tab[i][-1],tab[i][j]),basis[i]))
        p = tab[r][j]
        for i in range(m+1):
            a = tab[i][j]
            if i != r and a:
                tab[i] = primitive([p*x-a*z for x,z in zip(tab[i],tab[r])])
        basis[r] = j
    if tab[-1][-1] == 0:
        return None
    h = [Fraction(0)]*(2*k)
    for i,b in enumerate(basis):
        if b < 2*k:
            h[b] = Fraction(tab[i][-1],tab[i][b])
    y = [h[i]-h[i+k] for i in range(k)]
    den = lcm(*(x.denominator for x in y))
    y = [int(x*den) for x in y]
    gains = [sum(a*b for a,b in zip(w,y)) for w in R]
    assert min(gains)>=0 and max(gains)>0
    return y

@lru_cache(maxsize=30000)
def tangent(n, active):
    ij, _, F = model(n)
    d = len(ij)
    R = {primitive(tuple(map(int,F[i,:d]))) for i in active}
    T = [tuple(int(i==j) for j in range(d)) for i in range(d)]
    all_equal = False
    while True:
        R = {w for w in R if any(w)}
        if not R:
            return tuple(zip(*T))
        p = next((w for w in R if tuple(-x for x in w) in R), None)
        if p is None:
            if not all_equal:
                y = improving_ray(sorted(R))
                if y is not None:
                    return (tuple(sum(a*b for a,b in zip(w,y)) for w in T),)
                all_equal = True
            p = min(R)
        # p*y=0 is forced, either by opposite inequalities or by LP optimum 0.
        j = min((i for i,x in enumerate(p) if x),key=lambda i:abs(p[i]))
        def restrict(w):
            return tuple(p[j]*w[i]-w[j]*p[i] for i in range(len(p)) if i!=j)
        R = {primitive(restrict(w)) for w in R}
        T = [restrict(w) for w in T]

def full_rows(lam,mu,nu,u,q=1):
    ij, X, _ = model(len(nu))
    tail = lam + tuple(b-a for a,b in zip(lam,nu)) + mu
    z = tuple(u) + tuple(q*x for x in tail)
    return tuple(tuple(sum(int(a)*b for a,b in zip(X[r,j],z))
                       for j in range(r+1)) for r in range(len(nu)))

def verify(rows,lam,mu,nu,q):
    n = len(nu)
    totals = [0]*n
    for r,row in enumerate(rows):
        assert min(row)>=0 and sum(row)==q*(nu[r]-lam[r])
        for j in range(1,r+1):
            assert totals[j]+row[j] <= totals[j-1]
        if r:
            for j in range(r+1):
                assert q*lam[r]+sum(row[:j+1]) <= q*lam[r-1]+sum(rows[r-1][:j])
        for j,x in enumerate(row):
            totals[j] += x
    assert totals == [q*x for x in mu]

examples = set()
def test(lam,mu,nu,V):
    n = len(nu)
    A,B,C = V
    D = [b-a for a,b in zip(A,B)]
    E = [c-a for a,c in zip(A,C)]
    d = len(A)
    piv = next(((i,j) for i,j in combinations(range(d),2)
                if D[i]*E[j]!=D[j]*E[i]),None)
    if piv is None:
        return False
    i,j = piv
    det = D[i]*E[j]-D[j]*E[i]
    def residual(h):
        s,t = h[i]*E[j]-h[j]*E[i], D[i]*h[j]-D[j]*h[i]
        return [det*x-s*b-t*c for x,b,c in zip(h,D,E)]

    ij, _, F = model(n)
    tail = lam + tuple(b-a for a,b in zip(lam,nu)) + mu
    L = F[:,:d]
    S = L @ np.array(V).T + (F[:,d:] @ np.array(tail))[:,None]
    assert S.min()>=0
    active = tuple(map(int,np.flatnonzero(S.sum(axis=1)==0)))

    def witness(center,den,direction,reason):
        slopes = [sum(int(a)*b for a,b in zip(w,direction)) for w in L]
        k = max(1,-min(slopes))
        z = [k*a+b for a,b in zip(center,direction)]
        q = k*den
        g = gcd(q,*z)
        q,z = q//g,[x//g for x in z]
        tables = [full_rows(lam,mu,nu,u) for u in V]
        for table in tables:
            verify(table,lam,mu,nu,1)
        w = full_rows(lam,mu,nu,z,q)
        verify(w,lam,mu,nu,q)
        h = [x-q*a for x,a in zip(z,A)]
        s,t = h[i]*E[j]-h[j]*E[i],D[i]*h[j]-D[j]*h[i]
        bary = (1-Fraction(s+t,q*det),Fraction(s,q*det),Fraction(t,q*det))
        res = residual(h)
        assert any(res) or min(bary)<0
        print("WITNESS", (lam,mu,nu), "base row counts", tables,
              "q",q,"qv row counts",w,"reason",reason,
              "free coordinate order",ij,"pivot",piv,"det",det,
              "affine equation residuals for q(v-A)",res,
              "projected barycentric coordinates",tuple(map(str,bary)),
              "certified stretched lower bound",comb(q+2,2)+1,flush=True)
        raise SystemExit

    for ray in tangent(n,active):
        if any(residual(ray)):
            witness([sum(col) for col in zip(*V)],3,ray,"outside affine plane")

    # In the certified plane an LR slack positive at just vertex a
    # is exactly that vertex's barycentric coordinate times a positive constant.
    facets = []
    for a in range(3):
        b,c = (a+1)%3,(a+2)%3
        ids = np.flatnonzero((S[:,a]>0)&(S[:,b]==0)&(S[:,c]==0))
        if not len(ids):
            center = [x+y for x,y in zip(V[b],V[c])]
            witness(center,2,[x-2*y for x,y in zip(center,V[a])],
                    f"negative barycentric coordinate {a}")
        facets.append(int(ids[0]))

    if n not in examples:
        tables = [full_rows(lam,mu,nu,u) for u in V]
        for table in tables:
            verify(table,lam,mu,nu,1)
        print("FIRST TRIANGLE rank",n,(lam,mu,nu),"base row counts",tables,
              "facet slack triples",S[facets].tolist(),"free pivots",piv,
              "minor",det,flush=True)
        examples.add(n)
    return True

print("Counts per outer size and exact outer length: "
      "(nonempty ordered fibers, coefficient 3, noncollinear certified triangles)",flush=True)
for size in range(5,27):
    for n in (5,6):
        counts = [0,0,0]
        for nu in outers(size,n,size):
            for lam in inners(nu):
                if monotonic()-start > 235:
                    print("STOP partial",size,n,counts,"cache",tangent.cache_info(),flush=True)
                    raise SystemExit
                groups = fibers(lam,nu)
                counts[0] += len(groups)
                for mu,V in groups.items():
                    if len(V)==3:
                        counts[1] += 1
                        counts[2] += test(lam,mu,nu,V)
        print("COMPLETE",size,n,counts,"seconds",round(monotonic()-start,1),flush=True)
print("DONE",tangent.cache_info())
```
