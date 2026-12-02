```python
from collections import Counter, deque
from functools import cache
from itertools import combinations
from math import comb, gcd, prod
import numpy as np

def cross(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def hull(points):
    def chain(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and cross(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out
    return tuple(chain(points)[:-1] + chain(reversed(points))[:-1])

@cache
def bezout(x, y):
    return next((a,b) for a in range(-4,5) for b in range(-4,5) if a*x+b*y == 1)

@cache
def canonical(B):
    # Anchor an oriented edge, then remove the residual integral shear
    # by reducing the preceding vertex's first coordinate modulo its height.
    keys = []
    n = len(B)
    for step in (1,-1):
        for i, (x,y) in enumerate(B):
            ds = [(B[(i+step*j)%n][0]-x, B[(i+step*j)%n][1]-y) for j in range(n)]
            u,v = ds[1]
            g = gcd(u,v)
            u,v = u//g,v//g
            a,b = bezout(u,v)
            pq = [(a*h+b*k, step*(u*k-v*h)) for h,k in ds]
            shear = pq[-1][0]//pq[-1][1]
            keys.append(tuple((p-shear*q,q) for p,q in pq))
    return min(keys)

def facets(B):
    F = []
    for (x,y),(X,Y) in zip(B,B[1:]+B[:1]):
        g = gcd(X-x,Y-y)
        u,v = (Y-y)//g,(x-X)//g
        F.append((u,v,u*x+v*y))
    return tuple(F)

def mask(Q):
    return sum(1 << (5*x+y) for x,y in Q)

Q0 = tuple((x,y) for x in range(5) for y in range(5))
B0 = hull(Q0)
queue = deque([(B0,Q0)])
seen = {canonical(B0)}
bases = []
while queue:
    B,Q = queue.popleft()
    F = facets(B)
    I = sum(all(u*x+v*y < b for u,v,b in F) for x,y in Q)
    bh = [1,len(Q)-3,I]
    while not bh[-1]:
        bh.pop()
    bases.append((B,Q,F,I,bh == bh[::-1]))
    for p in B:
        R = tuple(q for q in Q if q != p)
        if len(R) < 3:
            continue
        H = hull(R)
        if len(H) >= 3:
            key = canonical(H)
            if key not in seen:
                seen.add(key)
                queue.append((H,R))
print("Lattice-equivalence classes by number of facets:",
      sorted(Counter(len(B) for B,*_ in bases).items()), flush=True)

def base_lift(B,Q,F,I):
    # Accept only strict lower unit triangles covering the entire area,
    # with every 3-clique filled and no 4-clique.
    p = np.array(Q,dtype=np.int64)
    x,y = p.T
    a,b,c = np.array(list(combinations(range(len(Q)),3))).T
    det = (x[b]-x[a])*(y[c]-y[a]) - (y[b]-y[a])*(x[c]-x[a])
    unit = abs(det) == 1
    a,b,c,d = a[unit],b[unit],c[unit],det[unit,None]
    dx,dy = x-x[a,None],y-y[a,None]
    wb = d*(dx*(y[c]-y[a])[:,None]-dy*(x[c]-x[a])[:,None])
    wc = d*((x[b]-x[a])[:,None]*dy-(y[b]-y[a])[:,None]*dx)
    area = sum(x0*y1-y0*x1 for (x0,y0),(x1,y1) in zip(B,B[1:]+B[:1]))
    def valid(h):
        gap = h-h[a,None] - wb*(h[b]-h[a])[:,None] - wc*(h[c]-h[a])[:,None]
        take = (gap.min(axis=1) >= 0) & ((gap == 0).sum(axis=1) == 3)
        if int(take.sum()) != area:
            return False
        T = list(zip(a[take].tolist(),b[take].tolist(),c[take].tolist()))
        E = {(i,j) for tri in T for i,j in combinations(tri,2)}
        adj = [0]*len(Q)
        for i,j in E:
            adj[i] |= 1<<j
            adj[j] |= 1<<i
        return (sum((adj[i]&adj[j]).bit_count() for i,j in E) == 3*len(T)
                and not any(adj[i]&adj[j]&adj[k] for i,j,k in T))
    rng = np.random.default_rng(mask(Q))
    norm = x*x+y*y
    if I == 1:
        h = 65536*norm + rng.integers(1024,size=len(Q))
        inside = [i for i,(X,Y) in enumerate(Q) if all(u*X+v*Y < z for u,v,z in F)]
        h[inside] -= 10**8
        if valid(h):
            return h.tolist()
    forms = [2*norm+x*y,2*norm-x*y,norm]
    forms += [norm+12*(u*x+v*y)**2 for u,v in
              [(1,0),(0,1),(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2),
               (3,1),(3,-1),(1,3),(1,-3),(3,2),(3,-2),(2,3),(2,-3)]]
    for noise in (1024,110000):
        for f in forms:
            h = 65536*f + rng.integers(noise,size=len(Q))
            if valid(h):
                return h.tolist()
    return None

def parameters(B,F):
    for r in range(1,5):
        for x in range(r*min(p[0] for p in B)+1,r*max(p[0] for p in B)):
            for y in range(r*min(p[1] for p in B)+1,r*max(p[1] for p in B)):
                c = tuple(r*b-u*x-v*y for u,v,b in F)
                D = 2+sum(c)-len(c)
                if min(c) >= 1 and D <= 20:
                    yield r,(x,y),c,D

def numerator(L,D):
    return [sum((-1)**j*comb(D+1,j)*L[k-j] for j in range(k+1))
            for k in range(len(L))]

def gammas(h,s):
    g = []
    for i in range(s//2+1):
        g.append(h[i]-sum(v*comb(s-2*a,i-a) for a,v in enumerate(g)))
    return tuple(g)

# k <= 10; each primitive normal coordinate has absolute value <= 4.
choose = [np.array([comb(z+e,e) for z in range(321)],dtype=object) for e in range(19)]
def counter_for(B,F):
    U,V,W = np.array(F,dtype=np.int64).T
    slacks,weights = {},{}
    def count(k,c):
        if k not in slacks:
            x,y = np.mgrid[k*min(p[0] for p in B):k*max(p[0] for p in B)+1,
                           k*min(p[1] for p in B):k*max(p[1] for p in B)+1]
            S = k*W[:,None]-U[:,None]*x.ravel()-V[:,None]*y.ravel()
            slacks[k] = S[:,(S >= 0).all(axis=0)]
        S = slacks[k]
        factors = []
        for i,ci in enumerate(c):
            if ci == 1:
                continue
            key = (k,i,ci-1)
            if key not in weights:
                weights[key] = choose[ci-1][S[i]]
            factors.append(weights[key])
        if not factors:
            return S.shape[1]
        z = factors[0]
        for factor in factors[1:]:
            z = z*factor
        return int(z.sum())
    return count

def independent(B,F,c,D,r):
    L = []
    for k in range(D+1):
        total = 0
        for x in range(k*min(p[0] for p in B),k*max(p[0] for p in B)+1):
            for y in range(k*min(p[1] for p in B),k*max(p[1] for p in B)+1):
                z = [k*b-u*x-v*y for u,v,b in F]
                if min(z) >= 0:
                    total += prod(comb(q+ci-1,ci-1) for q,ci in zip(z,c))
        L.append(total)
    h = numerator(L,D)
    s = D+1-r
    assert h[s+1:] == [0]*(D-s) and h[:s+1] == h[:s+1][::-1]
    return h[:s+1],gammas(h,s)

bc,stats,by_r,by_f = Counter(),Counter(),Counter(),Counter()
unresolved,negative = [],[]
mins = {}
benchmark = None
bases.sort(key=lambda z:(z[4],-len(z[0]),z[0]))
for B,Q,F,I,base_gor in bases:
    if I and len(Q)-I == 3:
        bc["impossible: primitive boundary triangle with interior points"] += 1
        continue
    params = list(parameters(B,F))
    lift = base_lift(B,Q,F,I)
    status = "certified" if lift is not None else "unresolved"
    bc[status] += 1
    if lift is None:
        unresolved.append(mask(Q))
    if not params:
        continue
    bc[status+" with parameters"] += 1
    count = counter_for(B,F)
    for r,m,c,D in params:
        s = D+1-r
        L = [1]+[count(k,c) for k in range(1,s//2+1)]
        g = gammas(numerator(L,D),s)
        unequal = len(set(c)) > 1
        priority = not base_gor and len(B) >= 5 and unequal
        stats[status,"all"] += 1
        by_r[status,r] += 1
        by_f[status,len(B)] += 1
        for label,cond in [("unequal",unequal),("priority",priority),("s>=4",s>=4),
                           ("negative",min(g)<0),("any zero",0 in g),
                           ("zero strictly intermediate i>=2",0 in g[2:-1])]:
            if cond:
                stats[status,label] += 1
        if priority and lift is not None:
            for i,v in enumerate(g[1:],1):
                mins[i] = min(mins.get(i,v),v)
        if min(g)<0 and len(negative)<12:
            negative.append((B,Q,F,lift,r,m,c,D,g))
        score = (priority and lift is not None, r>1, -abs(s-8), -max(g))
        if benchmark is None or score > benchmark[0]:
            benchmark = (score,(B,Q,F,lift,r,m,c,D,g))
print("Base classes:",dict(bc))
print("Parameter counts (all m on one representative, no automorphism quotient):",sorted(stats.items()))
print("By index:",sorted(by_r.items()),"By facet count:",sorted(by_f.items()))
print("Priority certified minimum at each defined index:",sorted(mins.items()))
print("Unresolved base masks (bit 5*x+y):",unresolved)
for label,item in [("benchmark",benchmark[1])]+[("negative",n) for n in negative[:3]]:
    B,Q,F,lift,r,m,c,D,g = item
    h,g2 = independent(B,F,c,D,r)
    assert g == g2
    print(label,dict(B=B,facets=F,r=r,m=m,c=c,D=D,h=h,gamma=g,
                     base_heights_in_sorted_lattice_point_order=lift))
```
