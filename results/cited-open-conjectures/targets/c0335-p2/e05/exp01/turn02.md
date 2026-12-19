```python
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from time import monotonic

S = 10**20
clock = monotonic()

def complete(n, d):
    adj = [[] for _ in range(n)]
    v = 1
    for u in range(n):
        for _ in range(min(n-v, d-(u != 0))):
            adj[u].append(v)
            adj[v].append(u)
            v += 1
    return adj

def perron(adj, steps=48):
    # Exact all-vertex distance multiplication by summing edge cuts.
    n = len(adj)
    par = [-1]*n
    order = [0]
    for v in order:
        for w in adj[v]:
            if w != par[v]:
                order.append(w)
                par[w] = v
    assert len(order) == n
    x = [1]*n
    for it in range(steps):
        m = x[:]
        for v in reversed(order[1:]):
            m[par[v]] += m[v]
        y = [0]*n
        y[0] = sum(m[1:])
        for v in order[1:]:
            y[v] = y[par[v]]+m[0]-2*m[v]
        if it+1 == steps:
            q = [F(a,b) for a,b in zip(y,x)]
            return min(q),max(q)
        x = y

def solve(n, d=4):
    C = complete(n,d)
    L,U = perron(C)
    scale = 10**15
    L,U = F((L*scale).__floor__(),scale),F(ceil(U*scale),scale)
    alo,ahi = (2*S/U).__floor__(),ceil(2*S/L)
    lo = (L/(2*n)).__floor__()
    half = n//2

    # At a global maximizer with H >= n-1, x = D x/z + c*1,
    # c >= 0, x > 0, sum(x) = z. The triangle inequality gives
    # min(x) >= ||x||^2/(2z) >= z/(2n), and edge differences <= 1.
    universal = lo+1
    while n*lo+sum(max(0,universal-lo-i) for i in range(n)) <= U:
        universal += 1
    # Root at a vertex-count centroid. At most one component at a
    # vertex p has x-mass > z/2; in every other component all potentials
    # are >= x_p. If there is a heavy component of size k, x_p <=
    # z/[2(n-k)]. Here k <= max(half,n-1-s) when s selected descendants
    # are grouped at p. The centroid itself therefore has x_p <= z/n.
    cap = [min(universal,
               ceil(max(U/n,U/(2*(s+1)))),
               ceil(U/n)+max(0,half-s)) for s in range(n)]
    assert all(cap[i]>=cap[i+1]>lo for i in range(n-1))

    # Scores are losses: H-(n-1) = max[4*x_root - (2/z)*sum x^2
    #                                    - sum_edges(x_child-x_parent-1)^2].
    # A branch loss is a*p^2 + 2*b*p + c. Its coefficients are enclosed
    # independently by integers / S, outward-rounded at every operation.
    def extend(f):
        al,bl,cl,au,bu,cu,key = f
        k,h = al+alo,au+ahi
        dl,dh = S+k,S+h
        v,t = S*(k+2*bl)-bu*bu,S*(h+2*bu)-bl*bl
        return (S*k//dl,S*(k+bl)//dh,cl+v//(dh if v>=0 else dl),
                -(-S*h//dh),-(-S*(h+bu)//dl),
                cu-((-t)//(dl if t>=0 else dh)),key)

    def above(h,g,l,r):
        # q=2p in [l,r]. Strict dominance on the entire real interval.
        a,b,c = h[0]-g[3],h[1]-g[4],h[2]-g[5]
        if a>0 and a*l < -2*b < a*r:
            return a*c>b*b
        return ((a*l+4*b)*l+4*c>0 and (a*r+4*b)*r+4*c>0)

    counts = [0,0]
    def prune(xs,p):
        counts[0] += len(xs)
        if len(xs)>1:
            l,r = 2*p,2*p+2
            g0,gm,g1 = (min(xs,key=lambda h:(h[3]*q+4*h[4])*q+4*h[5])
                        for q in (l,l+1,r))
            xs = [h for h in xs if
                  not (above(h,g0,l,r) or above(h,g1,l,r) or
                       (above(h,gm,l,l+1) or above(h,g0,l,l+1)) and
                       (above(h,gm,l+1,r) or above(h,g1,l+1,r)))]
        counts[1] += len(xs)
        return xs

    cache = lru_cache(None)
    children, attained = [],[]
    zero = (0,0,0,0,0,0,())

    @cache
    def branch(s):
        if s==1:
            fs = {zero}
        else:
            fs = {h for j in range(1,min(d-1,s-1)+1)
                  for bucket in forest(j,s-1) for h in bucket}
        xs = []
        for f in sorted(fs,key=lambda h:h[6]):
            h = extend(f)
            i = len(children)
            children.append(f[6])
            attained.append(len(f[6])==d-1 or any(attained[t] for t in f[6]))
            xs.append(h[:6]+((i,),))
        return [prune(xs,p) for p in range(lo,cap[s])]

    @cache
    def forest(j,s):
        if j==1:
            assert 1<=s<=half
            return branch(s)
        a,b = j//2,j-j//2
        buckets = [[] for _ in range(cap[s]-lo)]
        # Child IDs can be ordered arbitrarily, but IDs here are not
        # necessarily size-monotone (lazy recursion). Order by (size,ID)
        # below so the first group's mean size cannot exceed the second's.
        for k in range(max(a,s-b*half),min(a*half,s-b,s*a//j)+1):
            left,right = forest(a,k),forest(b,s-k)
            combined = {}
            for i,bucket in enumerate(buckets):
                for x in left[i]:
                    for y in right[i]:
                        if orderkey[x[6][-1]] > orderkey[y[6][0]]:
                            continue
                        key = x[6]+y[6]
                        h = combined.get(key)
                        if h is None:
                            h = tuple(x[t]+y[t] for t in range(6))+(key,)
                            combined[key] = h
                        bucket.append(h)
        return [prune(bucket,lo+i) for i,bucket in enumerate(buckets)]

    # Fill branch sizes in order; every child then has smaller ID than
    # every strictly larger branch. Initialize order keys before any use.
    orderkey = {}
    for s in range(1,half+1):
        first = len(children)
        branch(s)
        orderkey.update((i,(s,i)) for i in range(first,len(children)))

    @cache
    def shape(i):
        return tuple(sorted(shape(t) for t in children[i]))
    def encode(adj,u,p):
        return tuple(sorted(encode(adj,v,u) for v in adj[u] if v!=p))
    ckeys = {encode(C,u,-1) for u in range(n)}

    def rebuild(key):
        adj = [[]]
        def add(i,p):
            v = len(adj)
            adj.append([p])
            adj[p].append(v)
            for k in children[i]:
                add(k,v)
        for k in key:
            add(k,0)
        return adj

    roots = hits = below_degree = 0
    best = None
    for j in range(2,min(d,n-1)+1):
        # Search the larger class maxdeg <= d; retain attainment on every
        # witness. Proving uniqueness there also proves it at fixed d.
        fs = {h for bucket in forest(j,n-1) for h in bucket}
        for al,bl,cl,au,bu,cu,key in fs:
            roots += 1
            full = j==d or any(attained[i] for i in key)
            below_degree += not full
            if tuple(sorted(shape(i) for i in key)) in ckeys:
                assert full
                hits += 1
                continue
            ub = F(max((2*S-bl)**2,(2*S-bu)**2),S*(al+alo))-F(cl,S)
            if best is None or ub>best[0]:
                best = (ub,key,full)
            if ub>=0:
                T = rebuild(key)
                assert len(T)==n and (max(map(len,T))==d)==full
                lt,ut = perron(T,95)
                if ut<L and full:
                    print("COUNTEREXAMPLE",n,d,[(v,w) for v in range(n)
                          for w in T[v] if v<w],"U(T)",ut,"L(C)",L,flush=True)
                    return False
                if lt<=U:
                    print("INCONCLUSIVE",n,d,"maxdeg",max(map(len,T)),
                          "key",encode(T,0,-1),"bounds",lt,ut,L,U,flush=True)
                    return False
    assert hits>0
    print("CERT",n,d,"roots/C/below-degree",roots,hits,below_degree,
          "bucket entries before/after",*counts,"seconds",round(monotonic()-clock,2),
          flush=True)
    if n in (61,78,100,121,161) and best:
        ub,key,full = best
        T = rebuild(key)
        tl,tu = perron(T)
        print("DETAIL",n,"C enclosure",L,U,"representative max degree",max(map(len,T)),
              "H excess upper",F(ceil(ub*10**10),10**10),
              "rho difference enclosure in units of 1e-10",
              ((tl-U)*10**10).__floor__(),ceil((tu-L)*10**10),flush=True)
    branch.cache_clear()
    forest.cache_clear()
    shape.cache_clear()
    return True

for n in range(61,162):
    if monotonic()-clock>230 or not solve(n):
        break
```
