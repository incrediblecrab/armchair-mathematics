```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
import networkx as nx
from pysat.solvers import Glucose4

def triangulations(n):
    def face(*v):
        return tuple(sorted(v))
    seed = set(combinations(range(4), 3))
    for z in range(4, n):
        a, b, c = min(seed)
        seed.remove((a, b, c))
        seed.update([face(z, a, b), face(z, b, c), face(z, c, a)])
    buckets = defaultdict(list)
    queue = deque()
    def insert(F):
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(e for f in F for e in combinations(f, 2))
        key = tuple(sorted(tuple(sorted(G.degree[u] for u in G[v])) for v in G))
        if not any(nx.is_isomorphic(G, H) for H in buckets[key]):
            buckets[key].append(G)
            queue.append(F)
    insert(seed)
    while queue:
        F = queue.popleft()
        opp = defaultdict(list)
        for a, b, c in F:
            opp[a, b].append(c)
            opp[a, c].append(b)
            opp[b, c].append(a)
        yield sorted(F), opp
        for (a, b), (c, d) in opp.items():
            if tuple(sorted((c, d))) not in opp:
                insert((F - {face(a,b,c), face(a,b,d)}) |
                       {face(c,d,a), face(c,d,b)})

def ring(L):
    G = nx.Graph()
    G.add_nodes_from(range(2*L))
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L), (i,L+i), (L+i,L+(i+2)%L)])
    return G

def g6(G):
    return nx.to_graph6_bytes(G, header=False).decode().strip()

parents = []
small = Counter()
for n, expected in zip(range(6,11), [2,5,14,50,233]):
    seen = 0
    for faces, opposite in triangulations(n):
        seen += 1
        idx = {f:i for i,f in enumerate(faces)}
        D = nx.Graph()
        D.add_nodes_from(range(len(faces)))
        for (a,b),(c,d) in opposite.items():
            D.add_edge(idx[tuple(sorted((a,b,c)))], idx[tuple(sorted((a,b,d)))])
        if not any(nx.triangles(D).values()):
            small[len(D)] += 1
            if len(D) != 16 or not nx.is_isomorphic(D, ring(8)):
                parents.append((g6(D), D))
    assert seen == expected, (n, seen)
assert sum(small.values()) == 21
parents.extend((f"R{L}", ring(L)) for L in (8,12,16))
print("small parents by order:", sorted(small.items()),
      "distinct parents including rings:", len(parents), flush=True)

def clauses(G):
    # At least three colors. Surplus colors can be removed after solving.
    C = [[8*v+i+1 for i in S] for v in G for S in combinations(range(8),6)]
    C.extend([-8*u-i-1,-8*v-i-1] for u,v in G.edges for i in range(8))
    return C

def fixed(v, mask):
    return [(8*v+i+1)*(1 if mask>>i & 1 else -1) for i in range(8)]

def witness(S, G):
    positive = set(x for x in S.get_model() if x > 0)
    W = {v:sum(1<<i for i in [i for i in range(8) if 8*v+i+1 in positive][:3])
         for v in G}
    assert all(m.bit_count() == 3 for m in W.values())
    assert all(not W[u]&W[v] for u,v in G.edges)
    return W

def rows(W, T):
    return tuple(sorted(sum(1<<j for j,t in enumerate(T) if W[t]>>i & 1)
                        for i in range(8)))

# Four singleton rows, one at each terminal; four doubleton rows, the
# union of two (not necessarily different) perfect matchings on the ports.
M = [(3,12),(5,10),(9,6)]
profiles = []
for i,j in [(0,1),(0,2),(1,2),(0,0),(1,1),(2,2)]:
    R = (1,2,4,8) + M[i] + M[j]
    profiles.append(tuple(sum(1<<k for k,r in enumerate(R) if r>>t & 1)
                          for t in range(4)))

def edge(u,v):
    return tuple(sorted((u,v)))

D4 = tuple(sorted({tuple((k+s*i)%4 for i in range(4))
                   for k in range(4) for s in (-1,1)}))
patches = []
example = None
profile_counts = Counter()
for name,G in parents:
    planar,E = nx.check_planarity(G)
    assert planar and nx.node_connectivity(G) == 3
    aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    unseen = {edge(u,v) for u,v in G.edges}
    general = None
    local = Counter()
    while unseen:
        u,v = min(unseen)
        unseen -= {edge(f[u],f[v]) for f in aut}
        def after(x,y):
            N = list(E.neighbors_cw_order(x))
            i = N.index(y)
            return [N[(i+1)%3],N[(i+2)%3]]
        T = tuple(after(u,v) + after(v,u))
        assert len(set(T)) == 4
        stab = tuple(sorted({tuple(T.index(f[t]) for t in T) for f in aut
                             if edge(f[u],f[v]) == (u,v)}))
        assert set(stab) <= set(D4)
        H = G.copy()
        H.remove_nodes_from([u,v])
        W = None
        with Glucose4(bootstrap_with=clauses(H)) as solver:
            for k, masks in enumerate(profiles):
                if any(H.has_edge(T[a],T[b]) and masks[a]&masks[b]
                       for a,b in combinations(range(4),2)):
                    continue
                A = [lit for t,m in zip(T,masks) for lit in fixed(t,m)]
                solver.conf_budget(3000)
                if solver.solve_limited(assumptions=A) is True:
                    W = witness(solver,H)
                    assert tuple(W[t] for t in T) == masks
                    break
        structured = W is not None
        if not structured:
            k = -1
            if general is None:
                with Glucose4(bootstrap_with=clauses(G)) as solver:
                    assert solver.solve(assumptions=fixed(u,7)+fixed(v,56))
                    general = witness(solver,G)
            W = {x:general[x] for x in H}
        R = rows(W,T)
        assert all(sum(r>>i & 1 for r in R)==3 for i in range(4))
        patches.append((name,(u,v),T,stab,R,structured))
        profile_counts[k] += 1
        local[k] += 1
        if name == "R16" and example is None:
            example = (name,(u,v),T,sorted(W.items()),R)
    print("parent",name,"edge orbits",sum(local.values()),
          "first certified profile (-1=unrestricted):",dict(local),flush=True)

def compose(p,q):
    return tuple(p[i] for i in q)
def inv(p):
    return tuple(p.index(i) for i in range(4))
@lru_cache(None)
def representatives(A,B,exchange):
    todo = set(D4)
    reps = []
    while todo:
        p = min(todo)
        orbit = {compose(b,compose(p,a)) for a in A for b in B}
        if exchange:
            orbit |= {inv(q) for q in orbit}
        todo -= orbit
        reps.append(p)
    return tuple(reps)

@lru_cache(None)
def permrows(R,p):
    return tuple(sorted(sum(1<<p[i] for i in range(4) if r>>i & 1) for r in R))

@lru_cache(None)
def couple(R,S):
    # Exact bipartite matching of the eight rows; a matched pair contributes
    # one unit to the joint 16-by-16 mask table, in units of 1/8.
    mate = [-1]*8
    def augment(i,seen):
        for j,s in enumerate(S):
            if j not in seen and not R[i]&s:
                seen.add(j)
                if mate[j] < 0 or augment(mate[j],seen):
                    mate[j] = i
                    return True
        return False
    return all(augment(i,set()) for i in range(8))

total = ok = 0
left = []
for i,P in enumerate(patches):
    for j in range(i+1):
        Q = patches[j]
        for p in representatives(P[3],Q[3],i==j):
            total += 1
            if couple(permrows(P[4],p), Q[4]):
                ok += 1
            else:
                left.append((P[:3],Q[:3],p))
print("edge orbits:",len(patches),"profile histogram:",dict(profile_counts))
print("unordered patch pairs:",len(patches)*(len(patches)+1)//2,
      "matching classes modulo parent edge stabilizers and side exchange:",total,
      "exact positive joint tables:",ok,"unresolved:",len(left))
print("largest-ring example (parent,deleted,cyclic ports,vertex color masks,sorted terminal rows):",
      example)
if left:
    print("first unresolved (not certificates of infeasibility):",left[:8])
```
