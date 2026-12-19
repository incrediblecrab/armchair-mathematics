```python
from fractions import Fraction as F
from collections import deque
from functools import lru_cache
from time import monotonic
from math import ceil

S = 10**20
start = monotonic()

def graph(n, delta):
    adj = [[] for _ in range(n)]
    v = 1
    for u in range(n):
        for _ in range(min(n-v, delta-(u != 0))):
            adj[u].append(v)
            adj[v].append(u)
            v += 1
    return adj

def distances(adj):
    rows = []
    for u in range(len(adj)):
        d = [-1]*len(adj)
        d[u] = 0
        q = deque([u])
        while q:
            v = q.popleft()
            for w in adj[v]:
                if d[w] < 0:
                    d[w] = d[v]+1
                    q.append(w)
        rows.append(d)
    return rows

def perron(adj, steps):
    D = distances(adj)
    x = [1]*len(adj)
    for _ in range(steps):
        y = [sum(a*b for a,b in zip(row,x)) for row in D]
        L = min(F(b,a) for a,b in zip(x,y))
        U = max(F(b,a) for a,b in zip(x,y))
        x = y
    return L,U

def test(n, delta=4):
    C = graph(n,delta)
    L,U = perron(C,40)
    den = 10**14
    L,U = F((L*den).__floor__(),den), F(ceil(U*den),den)
    print("PAIR", n,delta,"rho(C) in",str(L),str(U),flush=True)
    lo = int(L//(2*n))
    half = n//2
    rootcap = ceil(2*U/n-lo)
    alo,ahi = int((2*S/U).__floor__()),ceil(2*S/L)

    @lru_cache(None)
    def domain(s):
        # x sums to z. At a maximizer with H >= n-1 every x >= z/(2n)
        # and |x_v-x_w| <= 1 on each edge. At the centroid at most one
        # outgoing branch descends initially; the other branches ascend.
        p = lo+1
        while (n*lo + p-lo +
               sum(max(0,p-lo-i) for i in range(1,s+1)) +
               sum(max(0,p-lo-i) for i in range(1,n-s))) <= U:
            p += 1
        return min(p, rootcap+max(0,half-s))

    # Polynomials are loss A*p^2 + 2*B*p + C. Store outward-rounded
    # coefficient intervals times S, then an immutable reconstruction key.
    def extend(f):
        al,bl,cl,au,bu,cu,w = f
        k,h = al+alo,au+ahi
        dl,dh = S+k,S+h
        v = S*k+2*S*bl-bu*bu
        t = S*h+2*S*bu-bl*bl
        return (S*k//dl, S*(k+bl)//dh, cl+v//(dh if v>=0 else dl),
                -(-S*h//dh), -(-S*(h+bu)//dl),
                cu-((-t)//(dl if t>=0 else dh)), w)

    def above(d,l,r):
        a,b,c = d
        if a>0 and a*l < -b < a*r:
            return a*c>b*b
        return (a*l+2*b)*l+c>0 and (a*r+2*b)*r+c>0

    def prune(xs,s):
        if len(xs)<2:
            return xs
        l,r = lo,domain(s)
        grid = list(range(l,r+1,2))
        if grid[-1]!=r:
            grid.append(r)
        refs = [min(xs,key=lambda h:(h[3]*p+2*h[4])*p+h[5]) for p in grid]
        unique = list(dict.fromkeys(refs))
        keep = []
        for h in xs:
            if h in unique:
                keep.append(h)
                continue
            ds = {g:(h[0]-g[3],h[1]-g[4],h[2]-g[5]) for g in unique}
            if any(above(d,l,r) for d in ds.values()):
                continue
            if all(any(above(ds[g],a,b) for g in (refs[i],refs[i+1]))
                   for i,(a,b) in enumerate(zip(grid,grid[1:]))):
                continue
            keep.append(h)
        return keep

    def rooted(adj,u,parent):
        return tuple(sorted(rooted(adj,v,u) for v in adj[u] if v!=parent))
    Ckeys = {rooted(C,u,-1) for u in range(n)}

    # Forests keyed by (number of child branches, their total size, flag).
    # All orderings are allowed after pruning; multiset keys remove duplicates.
    forests = {(0,0,False):[(0,0,0,0,0,0,())]}
    children = []
    flags = []
    seen_count = kept_count = 0
    for s in range(1,n):
        if monotonic()-start > 235:
            print("BUDGET before forest size",s,flush=True)
            return False
        if s<=half:
            by = [[],[]]
            for j in range(delta):
                for flag in (False,True):
                    for f in forests.get((j,s-1,flag),()):
                        by[flag or j==delta-1].append(extend(f))
            for flag,items in enumerate(by):
                good = prune(items,s)
                seen_count += len(items)
                kept_count += len(good)
                arr = []
                for h in good:
                    k = len(children)
                    children.append(h[6])
                    flags.append(bool(flag))
                    arr.append(h[:6]+((k,),))
                forests[1,s,bool(flag)] = arr
        for j in range(2,delta+1):
            if j==delta and s<n-1:
                continue
            if s<j or s>j*half:
                continue
            by = [{},{}]
            for k in range(max(1,s-(j-1)*half),min(half,s-j+1)+1):
                for f1 in (False,True):
                    aa = forests.get((1,k,f1),())
                    if not aa:
                        continue
                    for f2 in (False,True):
                        bb = forests.get((j-1,s-k,f2),())
                        target = by[f1 or f2]
                        for a in aa:
                            for b in bb:
                                key = tuple(sorted(a[6]+b[6]))
                                if key not in target:
                                    target[key] = (a[0]+b[0],a[1]+b[1],a[2]+b[2],
                                                   a[3]+b[3],a[4]+b[4],a[5]+b[5],key)
            for flag,items in enumerate(by):
                good = prune(list(items.values()),s)
                seen_count += len(items)
                kept_count += len(good)
                forests[j,s,bool(flag)] = good
        if s in (10,20,30,40,50):
            print("forest size",s,"branch types",len(children),
                  "generated/retained",seen_count,kept_count,
                  "seconds",round(monotonic()-start,1),flush=True)

    @lru_cache(None)
    def shape(i):
        return tuple(sorted(shape(k) for k in children[i]))

    def unpack(key):
        adj = [[]]
        def add(i,p):
            v = len(adj)
            adj.append([p])
            adj[p].append(v)
            for k in children[i]:
                add(k,v)
        for i in key:
            add(i,0)
        return adj

    roots = excluded = complete = 0
    largest_upper = None
    for j in range(2,delta+1):
        for flag in (False,True):
            if not (flag or j==delta):
                continue
            for al,bl,cl,au,bu,cu,key in forests.get((j,n-1,flag),()):
                roots += 1
                if tuple(sorted(shape(i) for i in key)) in Ckeys:
                    complete += 1
                    continue
                # Upper bound on H-(n-1) after unconstrained root elimination.
                ub = F(max((2*S-bl)**2,(2*S-bu)**2),S*(al+alo))-F(cl,S)
                largest_upper = ub if largest_upper is None else max(largest_upper,ub)
                if ub<0:
                    excluded += 1
                    continue
                T = unpack(key)
                assert len(T)==n and max(map(len,T))==delta
                lt,ut = perron(T,70)
                if ut<L:
                    print("COUNTEREXAMPLE edges",
                          [(v,w) for v,row in enumerate(T) for w in row if v<w],
                          "U(T)",ut,"L(C)",L,flush=True)
                    return False
                if lt>U:
                    excluded += 1
                else:
                    print("UNRESOLVED",rooted(T,0,-1),lt,ut,flush=True)
                    return False
    assert complete and roots == complete+excluded
    print("CERTIFIED UNIQUE",n,delta,"root survivors/C/strict losers",
          roots,complete,excluded,"generated/retained",seen_count,kept_count,
          "largest non-C root excess upper (rounded upward to 1e-10)",
          None if largest_upper is None else F(ceil(largest_upper*10**10),10**10),
          flush=True)
    return True

for n in range(61,81):
    if not test(n):
        break
```
