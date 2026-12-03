```python
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
import gzip, json, time

p = Path("/home/runner/work/_temp/w/matchedtip-hm1w5ccs/assemblies.json.gz")
if not p.exists():
    p, = Path(".").glob("matchedtip-*/assemblies.json.gz")
with gzip.open(p, "rt") as f:
    records = json.load(f)
assert len(records) == 86

# Exact gluing test. A is the palette already seen at the attachment vertex
# (color 0). An injectively colored new block should add as many fresh
# neighbor colors there as possible. Its other vertices start satisfied.
templates = [[(0,1)], [(0,1),(1,2),(2,0)],
             [(0,1),(0,2),(1,2),(0,3),(1,3)]]
local_tests = 0
for es in templates:
    n = 1 + max(max(e) for e in es)
    for root in range(n):
        U = [u for u in range(n) if u != root]
        adj = {v for e in es if root in e for v in e if v != root}
        for mask in range(8):
            A = {j+1 for j in range(3) if mask >> j & 1}
            assert any(len(A | {c for u,c in zip(U,perm) if u in adj})
                       == min(3,len(A)+len(adj))
                       for perm in permutations((1,2,3),n-1))
            local_tests += 1
print("rooted block / incoming palette checks",local_tests,flush=True)

def tree_count(L):
    # Bareiss determinant of a connected multigraph's reduced Laplacian.
    # Positive definiteness makes every leading pivot nonzero.
    A = [r[:-1] for r in L[:-1]]
    last = 1
    for k in range(len(A)-1):
        row = A[k]
        pivot = row[k]
        assert pivot > 0
        for i in range(k+1,len(A)):
            s = A[i]
            a = s[k]
            if not a and pivot == last:
                continue
            for j in range(k+1,len(A)):
                s[j] = (s[j]*pivot - a*row[j])//last
        last = pivot
    return A[-1][-1]

def setup(fs):
    inc = defaultdict(list)
    rot = [{} for _ in range(15)]
    for i,f in enumerate(fs):
        for j,v in enumerate(f):
            a,b = f[j-1],f[(j+1)%len(f)]
            rot[v][a] = b
            inc[tuple(sorted((v,b)))].append(i)
    E = sorted(inc)
    assert len(E)==31 and all(len(inc[e])==2 for e in E)
    D = [[] for _ in fs]
    for h,e in enumerate(E):
        i,j = inc[e]
        assert i != j
        D[i].append((j,h))
        D[j].append((i,h))
    T = [i for i,f in enumerate(fs) if len(f)==3]
    Q = [i for i,f in enumerate(fs) if len(f)==4]
    assert (len(T),len(Q))==(10,8)
    pairs = [(i,j) for i in T for j,h in D[i] if j in T and i<j]
    assert len({v for pair in pairs for v in pair})==2*len(pairs)
    assert set().union(*(set(fs[i]) for i in Q))==set(range(15))
    return E,inc,rot,D,T,Q,pairs

def cyc(w):
    return min(tuple(w[i:]+w[:i]) for i in range(len(w)))

def direct(fs,E,rot,cut,keeptri,pairs):
    live = [e for h,e in enumerate(E) if h not in cut]
    N = [set() for _ in rot]
    for u,v in live:
        N[u].add(v)
        N[v].add(u)
    assert all(N)
    # Trace the inherited embedding; a bridge contributes both darts.
    darts = {(u,v) for u,ns in enumerate(N) for v in ns}
    walks = []
    while darts:
        a,b = next(iter(darts))
        u,v = a,b
        w = []
        while True:
            darts.remove((u,v))
            w.append(u)
            x = rot[v][u]
            while x not in N[v]:
                x = rot[v][x]
            u,v = v,x
            if (u,v)==(a,b):
                break
        walks.append(w)
    outer, = [w for w in walks if len(w)!=3]
    assert set(outer)==set(range(15)) and len(outer)>len(set(outer))
    assert {cyc(w) for w in walks if len(w)==3}=={cyc(fs[i]) for i in keeptri}

    def triangle_edges(i):
        w = fs[i]
        return {tuple(sorted((w[k-1],w[k]))) for k in range(3)}
    pieces = []
    paired = set()
    for i,j in pairs:
        if i in keeptri and j in keeptri:
            es = triangle_edges(i) | triangle_edges(j)
            assert len(es)==5 and len(set(fs[i]) | set(fs[j]))==4
            pieces.append(es)
            paired.update((i,j))
    pieces.extend(triangle_edges(i) for i in sorted(keeptri-paired))
    used = set().union(*pieces)
    pieces.extend([{e} for e in live if e not in used])
    assert sum(map(len,pieces))==len(live) and used<=set(live)

    at = [[] for _ in N]
    for i,es in enumerate(pieces):
        for v in {v for e in es for v in e}:
            at[v].append(i)
    c = [-1]*15
    c[0] = 0
    q = [0]
    done = set()
    seen = [set() for _ in N]
    for v in q:
        for i in at[v]:
            if i in done:
                continue
            done.add(i)
            vs = {u for e in pieces[i] for u in e}-{v}
            assert all(c[u]<0 for u in vs)
            nbr = sorted(u for u in vs if tuple(sorted((u,v))) in pieces[i])
            order = nbr + sorted(vs-set(nbr))
            colors = sorted(set(range(4))-{c[v]},key=lambda x:(x in seen[v],x))
            for u,x in zip(order,colors):
                c[u] = x
                q.append(u)
            for a,b in pieces[i]:
                seen[a].add(c[b])
                seen[b].add(c[a])
    assert len(done)==len(pieces) and len(q)==15
    deg = [len(ns) for ns in N]
    actual = [len({c[u] for u in ns}) for ns in N]
    assert all(c[u]!=c[v] for u,v in live)
    assert actual==[min(3,d) for d in deg]
    return live,list(cyc(outer)),c,deg,actual

totals = Counter()
samples = Counter()
byprofile = Counter()
minmax = defaultdict(list)
pairhist = Counter()
best = None
t0 = time.monotonic()
for ix,r in enumerate(records):
    fs = r["faces"]
    E,inc,rot,D,T,Q,pairs = setup(fs)
    shape = r["shape"]
    pairhist[shape,len(pairs)] += 1
    here = 0
    for mask in range(1<<10):
        chosen = Q+[v for j,v in enumerate(T) if mask>>j&1]
        idx = {v:i for i,v in enumerate(chosen)}
        reached = {chosen[0]}
        queue = [chosen[0]]
        cut = set()
        for v in queue:
            for u,h in D[v]:
                if u in idx and u not in reached:
                    reached.add(u)
                    queue.append(u)
                    cut.add(h)
        if len(queue)!=len(chosen):
            continue
        L = [[0]*len(chosen) for _ in chosen]
        for i,v in enumerate(chosen):
            for u,h in D[v]:
                if u in idx:
                    L[i][i] += 1
                    L[i][idx[u]] -= 1
        multiplicity = tree_count(L)
        assert multiplicity>0
        K = set(T)-reached
        a = sum(i in K and j in K for i,j in pairs)
        b = len(K)-2*a
        bridges = 14-2*b-3*a
        assert bridges>=0
        byprofile[bridges,b,a] += multiplicity
        here += multiplicity

        # Independently check one actual cut for EVERY feasible face subset,
        # not just one per assembly or per number of remaining triangles.
        live,walk,c,deg,actual = direct(fs,E,rot,cut,K,pairs)
        samples[shape] += 1
        score = (len(K),a,-deg.count(1),-max(deg))
        if best is None or score>best[0]:
            best = (score,dict(assembly=ix,shape=shape,history=r["history"],
                               H_count=r["count"],cut=sorted(E[h] for h in cut),
                               final_edges=live,outer=walk,colors=c,degrees=deg,
                               neighbor_counts=actual))
    totals[shape] += here
    minmax[shape].append(here)
    if (ix+1)%20==0:
        print("completed",ix+1,"elapsed seconds",round(time.monotonic()-t0,1),flush=True)

print("triangle adjacency matching sizes",sorted(pairhist.items()))
print("all dual trees by shape",dict(totals),"total",sum(totals.values()))
print("directly traced and colored by shape",dict(samples),"total",sum(samples.values()))
print("trees per assembly ranges",{s:(min(a),max(a)) for s,a in minmax.items()})
print("counts by (#bridge,#triangle block,#diamond block)",sorted(byprofile.items()))
print("example",json.dumps(best[1],separators=(",",":")))
```
