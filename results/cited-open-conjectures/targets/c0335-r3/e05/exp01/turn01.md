```python
from pathlib import Path
import tempfile, runpy

work = Path(tempfile.mkdtemp(prefix="distance_swap_"))
src = work / "experiment.py"
src.write_text(r'''
from collections import Counter
from fractions import Fraction
from time import monotonic

def times_D(parent, x):
    s = x.copy()
    n = len(s)
    for i in range(n-1, 0, -1):
        s[parent[i]] += s[i]
    z = [sum(s)-s[0]] + [0]*(n-1)
    for i in range(1, n):
        z[i] = z[parent[i]] + s[0] - 2*s[i]
    return z, s

def bounds(x, z):
    lo = hi = 0
    for i in range(1, len(x)):
        if z[i]*x[lo] < z[lo]*x[i]:
            lo = i
        if z[i]*x[hi] > z[hi]*x[i]:
            hi = i
    return z[lo], x[lo], z[hi], x[hi]

def experiment(n, k, audit=False):
    par = [-1] + [max(0,(v-2)//(k-1)) for v in range(1,n)]
    adj = [[] for _ in par]
    for v in range(1,n):
        adj[v].append(par[v])
        adj[par[v]].append(v)
    deg = list(map(len,adj))
    nsat = deg.count(k)
    assert max(deg) == k

    # A type is the exact sorted tuple of its child types, interned without collisions.
    ids, shapes = {}, [None]
    def intern(parts):
        key = tuple(sorted(parts))
        t = ids.get(key)
        if t is None:
            t = ids[key] = len(shapes)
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
            groups = {}
            for u,t in S.items():
                if u != prev:
                    if t in groups:
                        groups[t][1] += 1
                    else:
                        groups[t] = [u,1]
            ext[v,prev] = tuple(groups.values())
            if prev != -1 and par[prev] == v:
                up[prev] = intern(t for u,t in S.items() if u != prev)
    vertex_mult = Counter(full)
    representatives = {t:v for v,t in enumerate(full)}

    m0 = 16
    x = [1]*n
    for _ in range(m0):
        x,_ = times_D(par,x)
    z,s = times_D(par,x)
    c0 = bounds(x,z)
    cb = {m0:c0}
    def c_bounds(m):
        if m not in cb:
            w = x
            for _ in range(m-m0):
                w,_ = times_D(par,w)
            zz,_ = times_D(par,w)
            cb[m] = bounds(w,zz)
        return cb[m]
    norm = sum(t*t for t in x)
    base = sum(t*u for t,u in zip(x,z))
    threshold = (c0[2]*norm - c0[3]*base)//c0[3]
    mass = [{u:(s[0]-s[v] if par[v]==u else s[u]) for u in adj[v]} for v in range(n)]

    # Construct the exact rooted type of the exchanged tree, rooted at p.
    def changed_type(path,b,ta,tb):
        j = len(path)-1
        q,p = path[j],path[1]
        parts = [t for u,t in side[q].items() if u != path[j-1] and u != b]
        parts.append(ta)
        t = intern(parts)
        for i in range(j-1,1,-1):
            t = intern([t]+[h for u,h in side[path[i]].items()
                             if u != path[i-1] and u != path[i+1]])
        parts = [h for u,h in side[p].items() if u != path[0] and u != path[2]]
        return intern(parts+[t]+([tb] if b != -1 else []))

    # Orbit-compressed action of the *distance* matrix for a tree of rooted type t.
    child_groups = {}
    def powers(t):
        types, parent, mult, count, depth = [t],[-1],[1],[1],[0]
        for i,h in enumerate(types):
            if h not in child_groups:
                child_groups[h] = tuple(Counter(shapes[h]).items())
            for g,r in child_groups[h]:
                types.append(g)
                parent.append(i)
                mult.append(r)
                count.append(count[i]*r)
                depth.append(depth[i]+1)
        assert sum(count) == n
        wd = [h*r for h,r in zip(depth,count)]
        L = len(types)
        w = [1]*L
        for m in range(97):
            ss = w.copy()
            for i in range(L-1,0,-1):
                ss[parent[i]] += mult[i]*ss[i]
            zz = [sum(a*b for a,b in zip(wd,w))]+[0]*(L-1)
            for i in range(1,L):
                zz[i] = zz[parent[i]] + ss[0] - 2*ss[i]
            if m in (2,4,8,12,16,24,32,48,64,96):
                yield m,bounds(w,zz)
            w = zz

    def audit_tree(path,b,change,t):
        a,p,q = path[0],path[1],path[-1]
        G = [row.copy() for row in adj]
        G[p].remove(a); G[a].remove(p)
        if b != -1:
            G[q].remove(b); G[b].remove(q)
            G[p].append(b); G[b].append(p)
        G[q].append(a); G[a].append(q)
        assert max(map(len,G)) == k
        def encode(v,pr):
            return intern(encode(u,v) for u in G[v] if u != pr)
        assert t == encode(p,-1)
        D = []
        for v in range(n):
            dist = [-1]*n
            dist[v] = 0
            todo = [v]
            for j in todo:
                for u in G[j]:
                    if dist[u] < 0:
                        dist[u] = dist[j]+1
                        todo.append(u)
            assert len(todo) == n
            D.append(dist)
        def mv(w):
            return [sum(a*b for a,b in zip(row,w)) for row in D]
        assert sum(a*b for a,b in zip(x,mv(x))) == base+change
        w = mv(mv([1]*n))
        direct = bounds(w,mv(w))
        _,compressed = next(powers(t))
        assert all(direct[i]*compressed[i+1] == compressed[i]*direct[i+1]
                   for i in (0,2))

    ct = Counter()
    seen_result = {}
    records = []
    def test(path,b,ta,ma):
        a,p,q = path[0],path[1],path[-1]
        kind = 'move' if b == -1 else 'swap'
        tb = 0 if b == -1 else side[q][b]
        if ta == tb and not audit:
            ct[kind+'_iso_branch'] += 1
            return
        delta = ma-(0 if b == -1 else mass[q][b])
        change = 2*delta*(z[q]-z[p]-(len(path)-2)*delta)
        t = None
        if audit:
            t = changed_type(path,b,ta,tb)
            audit_tree(path,b,change,t)
        if ta == tb:
            ct[kind+'_iso_branch'] += 1
            return
        if change > threshold:
            ct[kind+'_ray'] += 1
            return
        if t is None:
            t = changed_type(path,b,ta,tb)
        if t in vertex_mult:
            ct[kind+'_iso_other'] += 1
            return
        if t not in seen_result:
            verdict = 'unresolved'
            for m,(ln,ld,un,ud) in powers(t):
                cl,cd,cu,ce = c_bounds(max(m0,m))
                if ln*ce > cu*ld:
                    verdict = 'ratio'
                    break
                if un*cd < cl*ud:
                    verdict = 'COUNTER'
                    break
            seen_result[t] = verdict
            if verdict != 'ratio':
                records.append((verdict,n,k,(p,a),(q,b),m,
                                str(Fraction(un,ud)),str(Fraction(cl,cd))))
        ct[kind+'_'+seen_result[t]] += 1

    # The stabilizer of an oriented path permutes equal off-path branches freely.
    # Extend once per branch type; weights count the underlying labeled paths.
    rawmove = rawswap2 = 0
    def visit(path,w,ta,ma):
        nonlocal rawmove,rawswap2
        a,p,q,prev = path[0],path[1],path[-1],path[-2]
        eligible = len(path) >= 3
        if eligible and deg[q] < k and (nsat > 1 or deg[p] != k or deg[q]+1 == k):
            rawmove += w
            test(path,-1,ta,ma)
        for b,r in ext[q,prev]:
            wr = w*r
            if eligible and full[a] <= full[b]:
                rawswap2 += wr*(1 if full[a] == full[b] else 2)
                test(path,b,ta,ma)
            path.append(b)
            visit(path,wr,ta,ma)
            path.pop()

    for h,a in representatives.items():
        for p,r in ext[a,-1]:
            visit([a,p],vertex_mult[h]*r,side[p][a],mass[p][a])
    assert rawswap2 == (n-1)*(n-2) - sum(d*(d-1) for d in deg)
    expected = sum(n-1-d for d in deg if d < k)
    if nsat == 1:
        expected -= (k-1)*sum(d < k-1 for d in deg)
    assert rawmove == expected
    return ct,records

def batch(start=4,stop=1024,seconds=235):
    tic = monotonic()
    totals = {k:Counter() for k in (3,4,6)}
    for n in range(start,stop+1):
        for k in totals:
            if k < n:
                counts,rec = experiment(n,k,audit=(n<=11))
                totals[k].update(counts)
                if rec:
                    print("EXCEPTIONAL",rec,flush=True)
                    if any(r[0]=='COUNTER' for r in rec):
                        return
        if n%128 == 0:
            print("through",n,"seconds",round(monotonic()-tic,1),flush=True)
        if monotonic()-tic >= seconds:
            break
    print("COVERAGE",start,n,"seconds",round(monotonic()-tic,1))
    for k,c in totals.items():
        print(k,dict(sorted(c.items())))
''')
print("SCRIPT", src, flush=True)
runpy.run_path(str(src))["batch"]()
```
