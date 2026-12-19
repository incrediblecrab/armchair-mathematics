```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

def edge(u, v):
    return (u, v) if u < v else (v, u)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b

def embeddings(G):
    E = {edge(u, v) for u, v in G.edges()}
    u, v = max(E, key=lambda e: (sum(G.degree(x) for x in e), e))
    E.remove((u, v))
    seen, ops = {u, v}, []
    while E:
        inside = [e for e in E if set(e) <= seen]
        if inside:
            a, b = min(inside)
            leaf = False
        else:
            e = min(e for e in E if set(e) & seen)
            a, b = e if e[0] in seen else e[::-1]
            seen.add(b)
            leaf = True
        E.remove(edge(a, b))
        ops.append((a, b, leaf))
    def rec(F, k):
        if k == len(ops):
            yield F
            return
        a, b, leaf = ops[k]
        for j, f in enumerate(F):
            if a not in f or (not leaf and b not in f):
                continue
            rest = F[:j] + F[j+1:]
            for i, x in enumerate(f):
                if x != a:
                    continue
                if leaf:
                    yield from rec(rest + (f[:i+1] + (b, a) + f[i+1:],), k+1)
                else:
                    for h, y in enumerate(f):
                        if y == b:
                            p, q = sorted((i, h))
                            yield from rec(rest + (f[p:q+1], f[q:] + f[:p+1]), k+1)
    return list(rec(((u, v),), 0))

def decorated_reps(edges, autos, r):
    idx = {e:i for i,e in enumerate(edges)}
    perms = {tuple(idx[edge(f[a], f[b])] for a,b in edges) for f in autos}
    for S in combinations(range(len(edges)), r):
        orbit = {tuple(sorted(p[i] for i in S)) for p in perms}
        if S != min(orbit):
            continue
        stabilizer = {tuple(S.index(p[i]) for i in S) for p in perms
                      if tuple(sorted(p[i] for i in S)) == S}
        for d in product((2,3,4,5), repeat=r):
            dorbit = {tuple(d[j] for j in q) for q in stabilizer}
            if d == min(dorbit):
                yield tuple(zip(S, d)), len(orbit)*len(dorbit)

def decorate(G, edges, spec):
    N = [set() for _ in G]
    paths = {}
    lengths = dict(spec)
    long_interior = 0
    for i, (a,b) in enumerate(edges):
        d = lengths.get(i, 1)
        P = (a, *range(len(N), len(N)+d-1), b)
        N.extend(set() for _ in range(d-1))
        if d == 5:
            long_interior |= sum(1 << x for x in P[1:-1])
        for u,v in zip(P, P[1:]):
            N[u].add(v)
            N[v].add(u)
        paths[a,b], paths[b,a] = P[:-1], P[:0:-1]
    return [tuple(sorted(v)) for v in N], paths, long_interior

def minimal_locks(N):
    n = len(N)
    var = lambda v,c: 1+4*v+c
    flag = lambda v: 1+4*n+v
    aux = 5*n
    cnf = []
    def neq(a,b,active):
        cnf.extend([[-active,-var(a,c),-var(b,c)] for c in range(4)])
    low = high = 0
    for v,nb in enumerate(N):
        cnf.append([var(v,c) for c in range(4)])
        cnf.extend([[-var(v,i),-var(v,j)] for i,j in combinations(range(4),2)])
        if len(nb) in (2,3):
            low |= 1<<v
            for a,b in combinations(nb,2):
                neq(a,b,flag(v))
        if len(nb) in (4,5):
            high |= 1<<v
            options = []
            for tri in combinations(nb,3):
                aux += 1
                options.append(aux)
                for a,b in combinations(tri,2):
                    neq(a,b,aux)
            cnf.append([-flag(v),*options])
    ans = []
    with Minisat22(bootstrap_with=cnf) as sat:
        @cache
        def query(S):
            if sat.solve(assumptions=[flag(v) for v in bits(S)]):
                return -1
            return sum(1 << (x-flag(0)) for x in sat.get_core())
        full_unsat = query(low | high) != -1
        if not full_unsat:
            return False, ans
        for k in (2,3):
            for T in combinations(bits(high), k):
                H = sum(1<<v for v in T)
                todo, visited, minima, satmax = [low], set(), [], []
                while todo:
                    U = todo.pop()
                    if U in visited:
                        continue
                    visited.add(U)
                    if any((U & m) == U for m in satmax):
                        continue
                    M = next((m for m in minima if (U&m)==m),None)
                    if M is None:
                        core = query(H | U)
                        if core == -1:
                            satmax = [m for m in satmax if (m & U) != m]
                            satmax.append(U)
                            continue
                        M = core & U
                        for v in tuple(bits(M)):
                            if not (M >> v) & 1:
                                continue
                            c = query(H | (M ^ (1<<v)))
                            if c != -1:
                                M &= c
                        assert query(H|M) != -1
                        assert all(query(H|(M^(1<<v))) == -1 for v in bits(M))
                        minima.append(M)
                        if all(query((H^(1<<v))|M) == -1 for v in T):
                            ans.append((T,M))
                    todo.extend(U^(1<<v) for v in bits(M))
    return full_unsat, ans

def fill_face(walk, locked, original):
    f = list(walk)
    forced, triangles = set(), []
    while len(f)>3:
        i = next((i for i,v in enumerate(f) if (locked>>v)&1), None)
        if i is None:
            break
        a,x,b = f[i-1],f[i],f[(i+1)%len(f)]
        e = edge(a,b)
        if a==b or ((locked>>a)|(locked>>b))&1 or e in original or e in forced:
            return None
        forced.add(e)
        triangles.append((a,x,b))
        del f[i]
    if len(f)==3:
        assert len(set(f))==3
        triangles.append(tuple(f))
    elif len(set(f))==len(f):
        triangles.extend((a,f[(i+1)%len(f)],-1) for i,a in enumerate(f))
    else:
        for i,a in enumerate(f):
            j=(i+1)%len(f)
            triangles.extend(((a,f[j],~j),(a,~j,~i),(~i,~j,~len(f))))
    return forced,triangles

def cover(E):
    if not E:
        return 0
    return 1+min(cover([p for p in E if x not in p]) for x in E[0])

def certify(N, F, info, outer, locked):
    faces = [F[outer]]
    fresh = len(N)
    for h,entry in enumerate(info):
        if h == outer:
            continue
        ren = {}
        for t in entry[1]:
            for x in t:
                if x < 0 and x not in ren:
                    ren[x] = fresh
                    fresh += 1
            faces.append(tuple(ren.get(x,x) for x in t))
    darts = Counter((f[i-1],x) for f in faces for i,x in enumerate(f))
    G = nx.Graph()
    G.add_edges_from(darts)
    assert all(x!=y and c==darts[y,x]==1 for (x,y),c in darts.items())
    assert nx.is_connected(G) and len(G)-G.number_of_edges()+len(faces)==2
    assert all(len(f)==len(set(f))==3 for f in faces[1:])
    for v in G:
        turns = {f[i-1]: f[(i+1)%len(f)] for f in faces for i,x in enumerate(f) if x==v}
        x = next(iter(G[v]))
        cycle = set()
        while x not in cycle:
            cycle.add(x)
            x = turns[x]
        assert cycle == set(G[v])
    assert all(set(G[v])==set(N[v]) for v in bits(locked))
    from pysat.solvers import Glucose3
    var = lambda v,c: 1+4*v+c
    with Glucose3() as sat:
        for v in G:
            sat.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sat.add_clause([-var(v,a),-var(v,b)])
        for v in G:
            for C in combinations(range(4),min(3,G.degree(v))-1):
                sat.add_clause([var(w,c) for w in G[v] for c in range(4) if c not in C])
        assert not sat.solve()
    print("COUNTEREXAMPLE faces_outer_first",faces,"unrestricted_valid_maps",0,flush=True)

def scan(name, G, r):
    E = sorted(edge(u,v) for u,v in G.edges())
    autos = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    layouts = embeddings(G)
    stats, holes_hist = Counter(), Counter()
    best_example = None
    for spec,mult in decorated_reps(E,autos,r):
        stats["decoration_orbits"] += 1
        stats["labeled_edge_decorations"] += mult
        N, paths, long_interior = decorate(G,E,spec)
        blocked, locks = minimal_locks(N)
        if blocked:
            stats["all_stars_unsat_decorations"] += mult
        if not locks:
            continue
        stats["coupled_decorations"] += mult
        stats["coupled_orbits"] += 1
        orig = {edge(u,v) for u,nb in enumerate(N) for v in nb if u<v}
        best = [1000]*len(locks)
        for base in layouts:
            F = [tuple(y for i,x in enumerate(f) for y in paths[x,f[(i+1)%len(f)]])
                 for f in base]
            for j,(T,M) in enumerate(locks):
                assert not (M & long_interior)
                L = M | sum(1<<v for v in T)
                info = [fill_face(f,L,orig) for f in F]
                bad = {h for h,z in enumerate(info) if z is None}
                clash = [(a,b) for a,b in combinations(range(len(F)),2)
                         if a not in bad and b not in bad and info[a][0]&info[b][0]]
                holes = len(bad)+cover(clash)
                best[j] = min(best[j],holes)
                if holes<=1:
                    h = next(h for h in range(len(F)) if bad<={h} and all(h in e for e in clash))
                    print("seed",name,"subdivisions",[(E[i],d) for i,d in spec],
                          "T",T,"low",list(bits(M)),flush=True)
                    certify(N,F,info,h,L)
                    return True
        for (T,M),b in zip(locks,best):
            holes_hist[len(T),b] += mult
            rank = (b, M.bit_count(), tuple((E[i],d) for i,d in spec), T, tuple(bits(M)))
            if best_example is None or rank < best_example:
                best_example = rank
    from math import comb
    assert stats["labeled_edge_decorations"]==comb(len(E),r)*4**r
    print(name,"stretched_edges",r,dict(stats),"weighted_markings_(targets,min_open)",
          dict(sorted(holes_hist.items())),"best_(open,low_count,stretches,T,L)",best_example,
          "elapsed",round(monotonic()-start,1),flush=True)
    return False

pair11 = nx.empty_graph(11)
pair11.add_edges_from([(0,7),(0,8),(1,2),(1,9),(1,10),(2,9),(2,10),
                       (3,4),(3,8),(3,10),(4,8),(4,10),(5,6),(5,7),
                       (5,9),(6,7),(6,9)])
seeds = [("pair11",pair11),("triple7",nx.from_graph6_bytes(b"FxeHo")),
         ("pair8",nx.from_graph6_bytes(b"GxEKYo"))]
# On a path of length at least five, the distance-two inequalities split
# into two paths, each with at least two links between interface colors.
# Every assignment at the first two and last two vertices therefore lifts.
# No internal star on such a path can be in a minimal blocking set.
# All lengths >=5 also have the same locked-ear test: extra subdivisions
# are between unlocked internal vertices away from the endpoint ears.
start = monotonic()
for r in range(4):
    if any(scan(name,G,r) for name,G in seeds):
        break
```
