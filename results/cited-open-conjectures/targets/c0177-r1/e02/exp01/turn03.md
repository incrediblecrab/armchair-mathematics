```python
from collections import Counter, defaultdict, deque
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
offset = (0, 1, 2, 4)
mark = [[sum(1 << (o+t) for t in range(d,s)) for d in range(s+1)]
        for o,s in zip(offset,S)]
decode = {sum(mark[c][p[c]] for c in range(4)): i for i,p in enumerate(P)}
swap = [P.index((b,a,c,d)) for a,b,c,d in P]

def cubic_catalog(n):
    seed = nx.cycle_graph(n)
    seed.add_edges_from((i,i+n//2) for i in range(n//2))
    queue, seen, buckets, connected = deque(), set(), defaultdict(list), []
    def register(edges):
        key = tuple(sorted(edges))
        if key in seen:
            return
        seen.add(key)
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
        H.add_nodes_from((i,{"walk":labels[i]}) for i in range(n))
        H.add_edges_from(key)
        if any(nx.is_isomorphic(H,G,node_match=lambda a,b:a["walk"]==b["walk"])
               for G in buckets[sig]):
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
            if a==c or a==d or b==c or b==d:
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

def relation(F,u,v,witness=False):
    d = dict(nx.all_pairs_shortest_path_length(F))
    order = list(nx.bfs_tree(F,u))
    n = len(order)
    rows = []
    for x in order:
        bit = 1 << x
        rows.append([(c, bit, sum(1 << y for y in F if 0 < d[x][y] <= s),
                      mark[c][min(d[x][u],s)] | (mark[c][min(d[x][v],s)] << 7))
                     for c,s in enumerate(S)])
    masks, states, samples = [0]*4, set(), {}
    def dfs(k,h):
        if k == n:
            if witness and h not in states:
                samples[h] = "".join("AB23"[next(c for c in range(4) if masks[c] & (1<<x))]
                                     for x in range(n))
            states.add(h)
            return
        for c,b,f,t in rows[k]:
            if masks[c] & f or (c == 1 and not masks[0]):
                continue
            masks[c] ^= b
            dfs(k+1,h|t)
            masks[c] ^= b
    dfs(0,0)
    rel, assignments = set(), {}
    for h in sorted(states):
        i,j = decode[h&127],decode[h>>7]
        rel.update(((i,j),(swap[i],swap[j])))
        if witness:
            assignments[i,j] = samples[h]
            assignments[swap[i],swap[j]] = samples[h].translate(str.maketrans("AB","BA"))
    return rel, assignments

def matrix(R):
    rows = [0]*N
    for i,j in R:
        rows[i] |= J[j]
    return tuple(rows)

def build_ring(parts):
    G,ports = nx.Graph(),[]
    for F,u,v in parts:
        o = len(G)
        G.add_nodes_from(range(o,o+len(F)))
        G.add_edges_from((o+x,o+y) for x,y in F.edges())
        ports.append((o+u,o+v))
    G.add_edges_from((ports[i-1][1],ports[i][0]) for i in range(len(ports)))
    assert nx.is_connected(G) and all(t==3 for _,t in G.degree())
    return G

def petersen_blocks():
    F = nx.petersen_graph()
    F.remove_edge(0,1)
    R,samples = relation(F,0,1,True)
    M = matrix(R)
    for i in range(N):
        blocks = []
        for k in (2,3):
            for middle in product(range(N),repeat=k-1):
                walk = (i,)+middle+(i,)
                if all(M[a] & (1<<b) for a,b in zip(walk,walk[1:])):
                    blocks.append([samples[a,min(t for h,t in R if h==a and J[t] & (1<<b))]
                                   for a,b in zip(walk,walk[1:])])
                    break
        if len(blocks) == 2:
            for strings in (blocks[0],blocks[1],blocks[0]+blocks[1]):
                G = build_ring([(F,0,1)]*len(strings))
                d = dict(nx.all_pairs_shortest_path_length(G))
                w = "".join(strings)
                assert all(w[x]!=w[y] or d[x][y]>S["AB23".index(w[x])]
                           for x,y in combinations(G,2))
            print("Petersen edges without (0,1):", sorted(F.edges()),
                  "common starting profile",P[i],"2- and 3-fragment blocks",blocks,flush=True)
            return
    print("No common 2/3 starting profile",flush=True)

def certify(parts):
    G = build_ring(parts)
    print("CANDIDATE EDGES",sorted(tuple(sorted(e)) for e in G.edges()),flush=True)
    d = dict(nx.all_pairs_shortest_path_length(G))
    var = lambda x,c: 4*x+c+1
    cnf = []
    for x in G:
        cnf.append([var(x,c) for c in range(4)])
        cnf.extend([-var(x,a),-var(x,b)] for a,b in combinations(range(4),2))
    for x,y in combinations(G,2):
        cnf.extend([-var(x,c),-var(y,c)] for c,s in enumerate(S) if d[x][y]<=s)
    with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof()
    print("Full-distance UNSAT; CNF clauses",len(cnf),"proof lines",len(proof),
          "proof",proof,flush=True)
    raise SystemExit

def closure(examples):
    def pack(A):
        return sum(r << (N*i) for i,r in enumerate(A))
    minimal, masks = [],[]
    for A in sorted(examples,key=lambda M:sum(x.bit_count() for x in M)):
        z = pack(A)
        if not any((y&z)==y for y in masks):
            masks.append(z)
            minimal.append(A)
    def multiplier(B):
        cache = {0:0}
        def image(r):
            if r not in cache:
                b = r & -r
                cache[r] = B[b.bit_length()-1] | image(r^b)
            return cache[r]
        return lambda A:tuple(map(image,A))
    mul = [multiplier(B) for B in minimal]
    q,seen,hist = deque(),{},Counter()
    best = N+1
    def push(A,w):
        nonlocal best
        if A in seen:
            return
        tr = sum((r>>i)&1 for i,r in enumerate(A))
        if not tr:
            certify([examples[minimal[i]] for i in w])
        best = min(tr,best)
        seen[A] = w
        hist[len(w)] += 1
        q.append(A)
    for i,A in enumerate(minimal):
        for j,m in enumerate(mul):
            push(m(A),(i,j))
    while q:
        A = q.popleft()
        for j,m in enumerate(mul):
            push(m(A),seen[A]+(j,))
    print("SATURATED: generators",len(examples),"minimal",len(minimal),
          "reduced products",len(seen),"shortest lengths",sorted(hist.items()),
          "minimum diagonal count",best,flush=True)

start = monotonic()
petersen_blocks()
examples = {}
for n,target in [(4,1),(6,2),(8,5),(10,19),(12,85),(14,509)]:
    gs = cubic_catalog(n)
    assert len(gs)==target
    print("catalogue",n,len(gs),"elapsed",round(monotonic()-start,1),flush=True)
    nfrag = 0
    for k,G in enumerate(gs,1):
        for u,v in edge_reps(G):
            nfrag += 1
            F = G.copy()
            F.remove_edge(u,v)
            R,_ = relation(F,u,v)
            examples.setdefault(matrix(R),(F,u,v))
            examples.setdefault(matrix((b,a) for a,b in R),(F,v,u))
        if n == 14 and k % 100 == 0:
            print("order 14 progress",k,"elapsed",round(monotonic()-start,1),flush=True)
    print("order",n,"nonbridge edge orbits",nfrag,"cumulative matrices",len(examples),
          "elapsed",round(monotonic()-start,1),flush=True)
    if n >= 12:
        closure(examples)
```
