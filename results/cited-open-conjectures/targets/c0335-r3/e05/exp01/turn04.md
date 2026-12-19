```python
from collections import Counter
from time import monotonic

S = 10**12
best = {}
low = {}
for k in (3, 4, 6):
    for kind in ("move", "swap"):
        for geo in ("unequal depths", "equal depths, distinct root branches"):
            key = (k, kind, geo)
            best[key] = (S, None)
            low[key] = S

def bounds(x, z):
    i = j = 0
    for v in range(1, len(x)):
        if z[v]*x[i] < z[i]*x[v]:
            i = v
        if z[v]*x[j] > z[j]*x[v]:
            j = v
    return z[i], x[i], z[j], x[j]

def outward(a, b, c, d):
    return a*S//b, -((-c*S)//d)

def search(n, k):
    par = [-1] + [max(0, (v-2)//(k-1)) for v in range(1,n)]
    adj = [[] for _ in par]
    depth, branch = [0]*n, [-1]*n
    for v in range(1,n):
        p = par[v]
        adj[v].append(p)
        adj[p].append(v)
        depth[v] = depth[p]+1
        branch[v] = v if p == 0 else branch[p]
    deg = list(map(len,adj))
    nsat = deg.count(k)
    types, shapes = {}, [None]
    def intern(parts):
        h = tuple(sorted(parts))
        t = types.get(h)
        if t is None:
            t = types[h] = len(shapes)
            shapes.append(h)
        return t

    down, up, full = [0]*n, [0]*n, [0]*n
    for v in reversed(range(n)):
        down[v] = intern(down[u] for u in adj[v] if u != par[v])
    side, ext = [], {}
    orbit, orbit_ids = [0]*n, {}
    for v in range(n):
        if v:
            h = (orbit[par[v]], down[v])
            orbit[v] = orbit_ids.setdefault(h, len(orbit_ids)+1)
        V = {u:(up[v] if u == par[v] else down[u]) for u in adj[v]}
        full[v] = intern(V.values())
        side.append(V)
        for prev in [-1]+adj[v]:
            g = {}
            for u,t in V.items():
                if u != prev:
                    # Fix the specified BFS root, even if an unrooted
                    # automorphism could interchange the two sides of an edge.
                    g[0 if u == par[v] else t] = u
            ext[v,prev] = tuple(g.values())
            if prev >= 0 and par[prev] == v:
                up[prev] = intern(t for u,t in V.items() if u != prev)
    original = set(full)
    starts = {o:v for v,o in enumerate(orbit)}

    def mv(x):
        ss = x.copy()
        for v in range(n-1,0,-1):
            ss[par[v]] += ss[v]
        z = [sum(ss)-ss[0]] + [0]*(n-1)
        for v in range(1,n):
            z[v] = z[par[v]] + ss[0]-2*ss[v]
        return z,ss
    x = [1]*n
    for _ in range(16):
        x,_ = mv(x)
    z,ss = mv(x)
    c16 = bounds(x,z)
    mass = [{u:(ss[0]-ss[v] if u == par[v] else ss[u]) for u in adj[v]}
            for v in range(n)]
    base = sum(v*w for v,w in zip(x,z))
    norm = sum(v*v for v in x)
    caps = {key:val[0] for key,val in best.items() if key[0] == k}
    thresholds = {key:((S*c16[2]+cap*c16[3])*norm - S*c16[3]*base)//(S*c16[3])
                  for key,cap in caps.items()}

    def changed(path,b,ta,tb):
        a,p,q = path[0],path[1],path[-1]
        t = intern([ta]+[h for u,h in side[q].items() if u not in (path[-2],b)])
        for i in range(len(path)-2,1,-1):
            t = intern([t]+[h for u,h in side[path[i]].items()
                            if u not in (path[i-1],path[i+1])])
        return intern([t]+([tb] if b >= 0 else [])+
                      [h for u,h in side[p].items() if u not in (a,path[2])])

    groups = {}
    def ratios(t):
        H,P,M,N,L = [t],[-1],[1],[1],[0]
        for i,h in enumerate(H):
            if h not in groups:
                groups[h] = tuple(Counter(shapes[h]).items())
            for g,r in groups[h]:
                H.append(g); P.append(i); M.append(r)
                N.append(r*N[i]); L.append(L[i]+1)
        assert sum(N) == n
        w = [1]*len(H)
        wd = [d*r for d,r in zip(L,N)]
        for m in range(49):
            s = w.copy()
            for i in range(len(H)-1,0,-1):
                s[P[i]] += M[i]*s[i]
            zz = [sum(a*b for a,b in zip(wd,w))]+[0]*(len(H)-1)
            for i in range(1,len(H)):
                zz[i] = zz[P[i]]+s[0]-2*s[i]
            if m in (4,8,16,24,48):
                yield m,bounds(w,zz)
            w = zz

    c48 = None
    memo = {}
    def test(path,b,ta,sa,key):
        nonlocal c48
        p,q = path[1],path[-1]
        tb = side[q][b] if b >= 0 else 0
        if ta == tb:
            return
        d = sa-(mass[q][b] if b >= 0 else 0)
        if 2*d*(z[q]-z[p]-(len(path)-2)*d) > thresholds[key]:
            return
        t = changed(path,b,ta,tb)
        if t in original:
            return
        cap = caps[key]
        if (t,cap) not in memo:
            memo[t,cap] = None
            for m,(ln,ld,un,ud) in ratios(t):
                if m == 48 and c48 is None:
                    c48 = next(B for j,B in ratios(full[0]) if j == 48)
                cl,cd,cu,ce = c16 if m < 48 else c48
                if S*(ln*ce-cu*ld) > cap*ld*ce:
                    break
                if m == 48:
                    assert ln*ce > cu*ld, (n,k,path,b)
                    memo[t,cap] = (
                        *outward(ln*ce-cu*ld,ld*ce,un*cd-cl*ud,ud*cd),
                        *outward(cl,cd,cu,ce), *outward(ln,ld,un,ud))
        interval = memo[t,cap]
        if interval is not None:
            low[key] = min(low[key],interval[0])
            if interval[1] < best[key][0]:
                best[key] = (interval[1],(n,p,path[0],q,b,interval))

    def visit(path,ta,sa):
        a,p,q = path[0],path[1],path[-1]
        geo = None
        if len(path) >= 3:
            if depth[p] != depth[q]:
                geo = "unequal depths"
            elif branch[p] != branch[q]:
                geo = "equal depths, distinct root branches"
        if geo and deg[q] < k and (nsat>1 or deg[p]!=k or deg[q]+1==k):
            test(path,-1,ta,sa,(k,"move",geo))
        for b in ext[q,path[-2]]:
            if geo and orbit[a] <= orbit[b]:
                test(path,b,ta,sa,(k,"swap",geo))
            path.append(b)
            visit(path,ta,sa)
            path.pop()

    for a in starts.values():
        for p in ext[a,-1]:
            visit([a,p],side[p][a],mass[p][a])

tic = monotonic()
for n in range(4,1025):
    for k in (3,4,6):
        if k < n:
            search(n,k)
    if n%256 == 0:
        print("through",n,"seconds",round(monotonic()-tic,1),flush=True)
print("All endpoints divided by 10^12. Witness: n,p,a,q,b,(gapLo,gapHi,CLo,CHi,TLo,THi).")
for key,(upper,row) in best.items():
    if row is None:
        print(key,"all nonisomorphic gaps at least 1")
    else:
        print(key,"minimum enclosed by",low[key],upper,"witness",row)
```
