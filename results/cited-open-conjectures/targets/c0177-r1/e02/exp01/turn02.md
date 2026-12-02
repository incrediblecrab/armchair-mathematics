```python
from collections import defaultdict, Counter, deque
from itertools import combinations, product
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

S = (1, 1, 2, 3)
P = [p for p in product(*(range(s+1) for s in S)) if p.count(0) == 1]
N = len(P)
J = [sum(1 << j for j,q in enumerate(P)
         if all(a+1+b > s for a,b,s in zip(p,q,S))) for p in P]
def code(p):
    return sum(1 << (sum(S[:c])+t) for c,s in enumerate(S) for t in range(p[c],s))
decode = {code(p): i for i,p in enumerate(P)}

def cubic_catalog(n):
    # All simple realizations of one degree sequence are connected by 2-switches:
    # to give v its Havel-Hakimi neighbours, replace vx,yz by vy,xz when
    # deg(y)>=deg(x), vx exists and vy does not. A suitable z exists since
    # x, but not y, already sees v. Freeze v and continue on the residual graph.
    # Do NOT discard disconnected intermediate realizations.
    seed = nx.cycle_graph(n)
    seed.add_edges_from((i,i+n//2) for i in range(n//2))
    queue = deque()
    buckets = defaultdict(list)
    labelled = set()
    connected = []
    def register(edges):
        key = tuple(sorted(edges))
        if key in labelled:
            return
        labelled.add(key)
        a = np.zeros((n,n), dtype=np.int64)
        u,v = zip(*key)
        a[u,v] = a[v,u] = 1
        power = a @ a
        walks = []
        for k in range(3,10):
            power = power @ a
            walks.append(power.diagonal().tolist())
        labels = list(zip(*walks))
        sig = tuple(sorted(labels))
        H = nx.Graph()
        H.add_nodes_from((i,{"walk": labels[i]}) for i in range(n))
        H.add_edges_from(key)
        for G in buckets[sig]:
            if nx.is_isomorphic(H,G,node_match=lambda a,b:a["walk"]==b["walk"]):
                return
        buckets[sig].append(H)
        queue.append(key)
        if nx.is_connected(H):
            connected.append(H)
    register(tuple(sorted(e)) for e in seed.edges())
    while queue:
        key = queue.popleft()
        E = set(key)
        for (a,b),(c,d) in combinations(key,2):
            if len({a,b,c,d}) != 4:
                continue
            for x,y in (((a,c),(b,d)),((a,d),(b,c))):
                x,y = tuple(sorted(x)),tuple(sorted(y))
                if x not in E and y not in E:
                    register((E-{(a,b),(c,d)})|{x,y})
    return connected

def edge_reps(G):
    todo = {tuple(sorted(e)) for e in G.edges()} - {tuple(sorted(e)) for e in nx.bridges(G)}
    auto = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    while todo:
        u,v = min(todo)
        yield u,v
        todo -= {tuple(sorted((f[u],f[v]))) for f in auto}

def geometry(G):
    return [dict(nx.single_source_shortest_path_length(G,x)) for x in range(len(G))]

def relation(F,u,v):
    d = geometry(F)
    n = len(F)
    order = list(nx.bfs_tree(F,u))
    forbid = [[sum(1 << y for y in range(n) if 0 < d[x][y] <= s)
               for s in S] for x in order]
    bits = [1 << x for x in order]
    add = [[sum(1 << (7*j+sum(S[:c])+t) for j,z in enumerate((u,v))
                for t in range(d[x][z],s)) for c,s in enumerate(S)] for x in order]
    masks = [0]*4
    states = set()
    def dfs(i,state):
        if i == n:
            states.add(state)
            return
        b,f,h = bits[i],forbid[i],add[i]
        for c in range(4):
            if not masks[c] & f[c]:
                masks[c] ^= b
                dfs(i+1,state|h[c])
                masks[c] ^= b
    dfs(0,0)
    return {(decode[w & 127],decode[w >> 7]) for w in states}

def transition(pairs):
    rows = [0]*N
    for i,j in pairs:
        rows[i] |= J[j]
    return tuple(rows)

def multiplier(B):
    cache = {0:0}
    def image(r):
        if r not in cache:
            b = r & -r
            cache[r] = B[b.bit_length()-1] | image(r^b)
        return cache[r]
    return lambda A:tuple(map(image,A))

def certify(word,examples):
    G = nx.Graph()
    ports = []
    for A in word:
        F,u,v = examples[A]
        o = len(G)
        G.add_nodes_from(range(o,o+len(F)))
        G.add_edges_from((o+x,o+y) for x,y in F.edges())
        ports.append((o+u,o+v))
    G.add_edges_from((ports[i-1][1],ports[i][0]) for i in range(len(ports)))
    assert nx.is_connected(G) and all(t==3 for _,t in G.degree())
    print("CANDIDATE edges",sorted(tuple(sorted(e)) for e in G.edges()),flush=True)
    d = geometry(G)
    var = lambda x,c:4*x+c+1
    cnf = []
    for x in G:
        cnf.append([var(x,c) for c in range(4)])
        cnf.extend([-var(x,a),-var(x,b)] for a,b in combinations(range(4),2))
    for x,y in combinations(G,2):
        cnf.extend([-var(x,c),-var(y,c)] for c,s in enumerate(S) if d[x][y]<=s)
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as solver:
        assert not solver.solve()
        print("FULL DISTANCE UNSAT",len(cnf),"clauses; proof:",solver.get_proof(),flush=True)

def closure(examples):
    # Boolean products are monotone in each factor. Replace each generator by
    # an actual inclusion-minimal subgenerator. This preserves length and can
    # only remove diagonal entries; success for the reduced alphabet suffices.
    minimal = []
    sub = lambda A,B:all((a & b)==a for a,b in zip(A,B))
    for A in sorted(examples,key=lambda M:sum(x.bit_count() for x in M)):
        if not any(sub(B,A) for B in minimal):
            minimal.append(A)
    assert all(any(sub(B,A) for B in minimal) for A in examples)
    mult = [multiplier(B) for B in minimal]
    q,seen,hist = deque(),{},Counter()
    best = N+1
    def push(A,w):
        nonlocal best
        if A not in seen:
            tr = sum((r >> i)&1 for i,r in enumerate(A))
            if not tr:
                certify([minimal[j] for j in w],examples)
                raise SystemExit
            best = min(best,tr)
            seen[A] = w
            hist[len(w)] += 1
            q.append(A)
    for i,A in enumerate(minimal):
        for j,m in enumerate(mult):
            push(m(A),(i,j))
    while q:
        A = q.popleft()
        for j,m in enumerate(mult):
            push(m(A),seen[A]+(j,))
    print("distinct generators",len(examples),"minimal",len(minimal),
          "reduced closure",len(seen),"shortest lengths",sorted(hist.items()),
          "minimum diagonal count",best,flush=True)
    return minimal

start = monotonic()
examples = {}
def ingest(G):
    k = 0
    for u,v in edge_reps(G):
        k += 1
        F = G.copy()
        F.remove_edge(u,v)
        R = relation(F,u,v)
        examples.setdefault(transition(R),(F,u,v))
        examples.setdefault(transition((b,a) for a,b in R),(F,v,u))
    return k

ingest(nx.petersen_graph())
for n in (4,6,8,10,12):
    gs = cubic_catalog(n)
    assert len(gs)=={4:1,6:2,8:5,10:19,12:85}[n]
    counts = [ingest(G) for G in gs]
    print("order",n,"connected bases",len(gs),"nonbridge edge orbits",sum(counts),
          "cumulative library also includes Petersen; seconds",round(monotonic()-start,1),flush=True)
    minimal = closure(examples)

for A in minimal:
    F,u,v = examples[A]
    G = F.copy()
    G.add_edge(u,v)
    print("minimal generator",nx.to_graph6_bytes(G,header=False).decode().strip(),
          (u,v),"rows",A)
```
