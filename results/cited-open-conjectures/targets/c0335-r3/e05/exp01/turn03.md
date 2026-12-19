```python
from collections import Counter
from time import monotonic

SCALE = 10**12
CUT = 32  # Certify gaps above 1/32 cheaply; enclose every remaining gap.

def bounds(x, z):
    lo = hi = 0
    for i in range(1, len(x)):
        if z[i]*x[lo] < z[lo]*x[i]:
            lo = i
        if z[i]*x[hi] > z[hi]*x[i]:
            hi = i
    return z[lo], x[lo], z[hi], x[hi]

def enclose(a, b, c, d):
    return a*SCALE//b, -((-c*SCALE)//d)

def search(n, k):
    par = [-1] + [max(0, (v-2)//(k-1)) for v in range(1,n)]
    adj = [[] for _ in par]
    for v in range(1,n):
        adj[v].append(par[v])
        adj[par[v]].append(v)
    deg = list(map(len,adj))
    nsat = deg.count(k)
    types, shapes = {}, [None]
    def intern(parts):
        key = tuple(sorted(parts))
        t = types.get(key)
        if t is None:
            t = types[key] = len(shapes)
            shapes.append(key)
        return t

    down, up, full = [0]*n, [0]*n, [0]*n
    for v in reversed(range(n)):
        down[v] = intern(down[u] for u in adj[v] if u != par[v])
    side, ext = [], {}
    for v in range(n):
        S = {u:(up[v] if u == par[v] else down[u]) for u in adj[v]}
        side.append(S)
        full[v] = intern(S.values())
        for prev in [-1]+adj[v]:
            reps = {}
            for u,t in S.items():
                if u != prev:
                    reps[t] = u
            ext[v,prev] = tuple(reps.values())
            if prev != -1 and par[prev] == v:
                up[prev] = intern(t for u,t in S.items() if u != prev)
    starts = {t:v for v,t in enumerate(full)}

    def multiply(x):
        s = x.copy()
        for v in range(n-1,0,-1):
            s[par[v]] += s[v]
        z = [sum(s)-s[0]] + [0]*(n-1)
        for v in range(1,n):
            z[v] = z[par[v]] + s[0] - 2*s[v]
        return z,s
    x = [1]*n
    for _ in range(16):
        x,_ = multiply(x)
    z,s = multiply(x)
    c16 = bounds(x,z)
    mass = [{u:(s[0]-s[v] if u==par[v] else s[u]) for u in adj[v]}
            for v in range(n)]
    norm = sum(v*v for v in x)
    base = sum(v*w for v,w in zip(x,z))
    threshold = ((CUT*c16[2]+c16[3])*norm - CUT*c16[3]*base)//(CUT*c16[3])

    def newroot(path,b,ta,tb):
        a,p,q = path[0],path[1],path[-1]
        t = intern([ta]+[h for u,h in side[q].items() if u not in (path[-2],b)])
        for i in range(len(path)-2,1,-1):
            t = intern([t]+[h for u,h in side[path[i]].items()
                            if u not in (path[i-1],path[i+1])])
        return intern([t]+([tb] if b >= 0 else [])+
                      [h for u,h in side[p].items() if u not in (a,path[2])])

    groups = {}
    def ratios(t):
        H, P, M, N, L = [t],[-1],[1],[1],[0]
        for i,g in enumerate(H):
            if g not in groups:
                groups[g] = tuple(Counter(shapes[g]).items())
            for h,m in groups[g]:
                H.append(h); P.append(i); M.append(m)
                N.append(m*N[i]); L.append(L[i]+1)
        assert sum(N) == n
        w = [1]*len(H)
        wd = [h*r for h,r in zip(L,N)]
        for m in range(49):
            ss = w.copy()
            for i in range(len(H)-1,0,-1):
                ss[P[i]] += M[i]*ss[i]
            zz = [sum(a*b for a,b in zip(wd,w))]+[0]*(len(H)-1)
            for i in range(1,len(H)):
                zz[i] = zz[P[i]]+ss[0]-2*ss[i]
            if m in (4,8,16,24,48):
                yield m,bounds(w,zz)
            w = zz

    c48 = None
    memo, rows = {}, []
    def test(path,b,ta,sa):
        nonlocal c48
        p,q = path[1],path[-1]
        tb = side[q][b] if b >= 0 else 0
        if ta == tb:
            return
        delta = sa - (mass[q][b] if b >= 0 else 0)
        if 2*delta*(z[q]-z[p]-(len(path)-2)*delta) > threshold:
            return
        t = newroot(path,b,ta,tb)
        if t in starts:
            return
        if t not in memo:
            memo[t] = None
            for m,(ln,ld,un,ud) in ratios(t):
                if m == 48 and c48 is None:
                    c48 = next(B for j,B in ratios(full[0]) if j == 48)
                cl,cd,cu,ce = c16 if m < 48 else c48
                if CUT*(ln*ce-cu*ld) > ld*ce:
                    break
                if m == 48:
                    assert ln*ce > cu*ld, (n,k,path,b)
                    memo[t] = (
                        *enclose(ln*ce-cu*ld,ld*ce,un*cd-cl*ud,ud*cd),
                        *enclose(cl,cd,cu,ce), *enclose(ln,ld,un,ud))
        if memo[t] is not None:
            rows.append((*memo[t],n,k,p,path[0],q,b))

    def visit(path,ta,sa):
        a,p,q = path[0],path[1],path[-1]
        ok = len(path) >= 3
        if ok and deg[q] < k and (nsat>1 or deg[p]!=k or deg[q]+1==k):
            test(path,-1,ta,sa)
        for b in ext[q,path[-2]]:
            if ok and full[a] <= full[b]:
                test(path,b,ta,sa)
            path.append(b)
            visit(path,ta,sa)
            path.pop()

    for a in starts.values():
        for p in ext[a,-1]:
            visit([a,p],side[p][a],mass[p][a])
    return rows

tic = monotonic()
found = {(k,h):[] for k in (3,4,6) for h in ("swap","move")}
for n in range(4,1025):
    for k in (3,4,6):
        if n > k:
            for r in search(n,k):
                found[k,"move" if r[-1]<0 else "swap"].append(r)
    if n%256 == 0:
        print("through",n,"seconds",round(monotonic()-tic,1),flush=True)

print("row: gapLo,gapHi,CLo,CHi,TLo,THi,n,k,p,a,q,b; endpoints / 10^12")
for key,rows in found.items():
    if not rows:
        print(key,"all nonisomorphic gaps strictly above 1/32")
        continue
    best = min(rows,key=lambda r:r[1])
    tied = [r for r in rows if r[0] <= best[1]]
    print(key,"retained",len(rows),"best",best,"overlapping",len(tied),
          "lower bound for all others",
          min([SCALE//CUT]+[r[0] for r in rows if r[0]>best[1]]))
    if len(tied)>1:
        print("overlapping edits",[r[6:] for r in tied[:10]])
```
