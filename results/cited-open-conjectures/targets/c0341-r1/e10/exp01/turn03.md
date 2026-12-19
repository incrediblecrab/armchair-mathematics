```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

def edge(u, v):
    return (u, v) if u < v else (v, u)

def arcs(f):
    return list(zip(f, f[1:] + f[:1]))

def seed(t):
    c = (0, 1, 2, 5, 6, 3, 4)
    fs = [c, c[::-1]]
    v, j = 0, 0
    for i in range(t-1):
        f = fs[j]
        h = f.index(v)
        x, y = f[h-1], f[(h+1) % 7]
        z, a, b, u, q = range(7+5*i, 12+5*i)
        fs[j] = f[:h] + (z,) + f[h+1:]
        j = len(fs)
        fs.extend([(x,v,a,b,u,q,z), (y,z,q,u,b,a,v)])
        v = q
    return tuple(fs)

def validate(fs):
    t = len(fs)//2
    assert len(fs) == 2*t and all(len(f) == len(set(f)) == 7 for f in fs)
    D = Counter(a for f in fs for a in arcs(f))
    assert all(c == D[v,u] == 1 for (u,v),c in D.items())
    E = {edge(u,v) for u,v in D}
    G = nx.Graph(sorted(E))
    assert set(G) == set(range(5*t+2)) and nx.is_connected(G)
    assert len(G) - len(E) + len(fs) == 2
    rot = defaultdict(dict)
    for f in fs:
        for i,v in enumerate(f):
            rot[v][f[i-1]] = f[(i+1)%7]
    for v,r in rot.items():
        u = next(iter(r))
        seen = set()
        while u not in seen:
            seen.add(u)
            u = r[u]
        assert seen == set(G[v])
    return E

def options(fs):
    ops = []
    for i,j in combinations(range(len(fs)),2):
        f,g = fs[i],fs[j]
        shared = set(f) & set(g)
        if not 2 <= len(shared) <= 6:
            continue
        starts = [k for k in range(7) if f[k] in shared and f[k-1] not in shared]
        if len(starts) != 1:
            continue
        k = starts[0]
        f = f[k:] + f[:k]
        p = f[:len(shared)]
        if set(p) != shared:
            continue
        k = g.index(p[-1])
        g = g[k:] + g[:k]
        if g[:len(p)] != p[::-1]:
            continue
        C = (p[0],) + g[len(p):] + (p[-1],) + f[len(p):]
        assert len(set(C)) == len(C)
        h, mid = len(C)//2, p[1:-1]
        old = {edge(u,v) for u,v in zip(p,p[1:])}
        for k in range(1,h):
            d = C[k:] + C[:k]
            path = (d[0],) + mid + (d[h],)
            new = {edge(u,v) for u,v in zip(path,path[1:])}
            pair = (d[:h+1]+mid[::-1], d[h:]+(d[0],)+mid)
            ops.append((i,j,pair,old-new,new-old))
    return ops

def apply(fs,ops,ids):
    out = list(fs)
    for s in ids:
        i,j,pair,_,_ = ops[s]
        out[i],out[j] = pair
    return tuple(out)

def adjacency(n,E):
    A = [0]*n
    for u,v in E:
        A[u] |= 1<<v
        A[v] |= 1<<u
    return A

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def obstruction(A):
    for u,nu in enumerate(A):
        for v in bits(nu):
            c = nu & A[v]
            if c:
                return (u,v,next(bits(c)))
    for u,nu in enumerate(A):
        hi = ~((2<<u)-1)
        for a,b in combinations(bits(nu & hi),2):
            for x in bits(A[a] & hi & ~(1<<b)):
                ys = A[x] & A[b] & hi & ~(1<<a)
                if ys:
                    return (u,a,x,next(bits(ys)),b)
    return ()

def independent(A):
    @lru_cache(None)
    def rec(m):
        if not m:
            return 0
        best = -1
        for v in bits(m):
            d = (A[v] & m).bit_count()
            if d <= 1:
                return (1<<v) | rec(m & ~((1<<v)|A[v]))
            if d > best:
                best,s = d,v
        x = (1<<s) | rec(m & ~((1<<s)|A[s]))
        y = rec(m ^ (1<<s))
        return x if x.bit_count() >= y.bit_count() else y
    S = rec((1<<len(A))-1)
    rec.cache_clear()
    assert all(not S & A[v] for v in bits(S))
    return S

def dual_certificate(fs):
    E = validate(fs)
    t = len(fs)//2
    A = adjacency(5*t+2,E)
    assert not obstruction(A)
    owners = defaultdict(list)
    for i,f in enumerate(fs):
        for u,v in arcs(f):
            owners[edge(u,v)].append(i)
    rep = {}
    for e,ij in sorted(owners.items()):
        assert len(ij) == 2 and ij[0] != ij[1]
        rep.setdefault(tuple(sorted(ij)), e)
    M = nx.max_weight_matching(nx.Graph(list(rep)),maxcardinality=True)
    B = sorted(rep[tuple(sorted(pair))] for pair in M)
    assert len(B) == t
    assert all(sum(edge(u,v) in B for u,v in arcs(f)) == 1 for f in fs)
    H = nx.Graph()
    H.add_nodes_from(range(len(A)))
    H.add_edges_from(E.difference(B))
    assert nx.is_bipartite(H)
    Z = sorted({u for u,v in B})
    H.remove_nodes_from(Z)
    c = nx.bipartite.color(H)
    I = set()
    for comp in nx.connected_components(H):
        I.update(max(({v for v in comp if c[v] == j} for j in (0,1)),key=len))
    assert len(I) >= 2*t+1 and not any(u in I and v in I for u,v in E)
    alpha = independent(A).bit_count()
    assert len(I) <= alpha
    return alpha,B,Z,sorted(I)

def joint_search(fs,seconds):
    E = validate(fs)
    ops = options(fs)
    t = len(fs)//2
    target,n = 2*t+1,5*t+2
    faces,add,rem = defaultdict(list),defaultdict(list),defaultdict(list)
    clauses = []
    def exclusive(L):
        clauses.extend([-a,-b] for a,b in combinations(L,2))
    for k,(i,j,_,minus,plus) in enumerate(ops,1):
        faces[i].append(k)
        faces[j].append(k)
        for e in minus:
            rem[e].append(k)
        for e in plus:
            add[e].append(k)
    for L in faces.values():
        exclusive(L)
    top = len(ops)
    ev = {}
    for e in sorted(E | set(add)):
        sources = list(add[e])
        if e in E:
            top += 1
            clauses.append([top]+rem[e])
            clauses.extend([-top,-r] for r in rem[e])
            sources.append(top)
        exclusive(sources)
        top += 1
        ev[e] = top
        clauses.append([-top]+sources)
        clauses.extend([-s,top] for s in sources)
    potential = adjacency(n,ev)
    cuts = Counter()
    end = monotonic()+seconds
    with Solver(name='g4',bootstrap_with=clauses) as sat:
        while monotonic() < end:
            if not sat.solve():
                return "EXCLUDED",dict(cuts)
            pos = {k for k in sat.get_model() if k>0}
            chosen = {e for e,l in ev.items() if l in pos}
            A = adjacency(n,chosen)
            C = obstruction(A)
            if C:
                sat.add_clause([-ev[edge(u,v)] for u,v in arcs(C)])
                cuts["cycle"+str(len(C))] += 1
                continue
            S = independent(A)
            if S.bit_count() < target:
                out = apply(fs,ops,[s for s in range(len(ops)) if s+1 in pos])
                assert validate(out) == chosen and not obstruction(A)
                print("HIT", t, "edges",sorted(chosen),"faces",out,"odd girth",7,
                      "alpha",S.bit_count(),"independent",list(bits(S)),
                      "margin",2*n-5*S.bit_count(),flush=True)
                raise SystemExit
            while S.bit_count() > target:
                v = max(bits(S),key=lambda u:(potential[u]&S).bit_count())
                S ^= 1<<v
            sat.add_clause([ev[e] for e in combinations(bits(S),2) if e in ev])
            cuts["independent"] += 1
    return "PARTIAL",dict(cuts)

def next_root(fs,seen,rng):
    E = validate(fs)
    ops = options(fs)
    t = len(fs)//2
    pairs = [(a,b) for a,b in combinations(range(len(ops)),2)
             if set(ops[a][:2]).isdisjoint(ops[b][:2])]
    rng.shuffle(pairs)
    best = None
    tested = 0
    for a,b in pairs:
        _,_,_,ma,pa = ops[a]
        _,_,_,mb,pb = ops[b]
        base = E-ma-mb
        if pa & pb or base & (pa|pb):
            continue
        edges = base|pa|pb
        A = adjacency(5*t+2,edges)
        if obstruction(A):
            continue
        G = nx.Graph(sorted(edges))
        if any(nx.is_isomorphic(G,P) for P in seen):
            continue
        val = independent(A).bit_count()
        if best is None or val < best[0]:
            best = (val,apply(fs,ops,(a,b)),G)
        tested += 1
        if val <= 2*t+1 or tested >= 20:
            break
    if best is None:
        return None
    assert validate(best[1]) == {edge(u,v) for u,v in best[2].edges()}
    return best[1],best[2]

rng = Random(107)
for t in range(3,9):
    fs = seed(t)
    seed_edges = validate(fs)
    seen = [nx.Graph(sorted(seed_edges))]
    for depth in range(1,4):
        nxt = next_root(fs,seen,rng)
        if nxt is None:
            print("No unseen next root for",t,depth,flush=True)
            break
        fs,G = nxt
        seen.append(G)
        alpha,B,Z,I = dual_certificate(fs)
        status,cuts = joint_search(fs,6)
        print("t",t,"double-flip depth",depth,"odd girth",7,"alpha",alpha,
              "matching size",len(B),"witness size",len(I),status,cuts,flush=True)
        if t==3 and depth==1:
            E = validate(fs)
            print("Explicit altered embedding:",fs,"removed",sorted(seed_edges-E),
                  "inserted",sorted(E-seed_edges),"bipartizing edges",B,
                  "deleted endpoints",Z,"independent set",I,flush=True)
```
