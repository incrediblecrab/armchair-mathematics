```python
from itertools import combinations, product
from time import monotonic
import numpy as np
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

start = monotonic()
V = range(14)
A, B = range(7), range(7, 14)
ALL, AM = (1 << 14) - 1, 127
BM = ALL ^ AM
bit = [1 << i for i in V]
deletions = [s for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 106

def tree(name):
    if name.startswith("P"):
        return nx.path_graph(int(name[1:]))
    if name == "DS":
        return nx.Graph([(0,1),(0,2),(0,3),(1,4),(1,5)])
    g = nx.Graph()
    j = 0
    for length in map(int, name):
        p = 0
        for _ in range(length):
            j += 1
            g.add_edge(p, j)
            p = j
    return g

def colored(name, want, flip=False):
    g = tree(name)
    colors = nx.bipartite.color(g)
    a = colors[0] ^ flip
    if sum(c == a for c in colors.values()) != want:
        a ^= 1
    assert sum(c == a for c in colors.values()) == want
    return g, {v for v in g if colors[v] == a}

types = []
for name, flip in [("P6",False),("DS",False),("122",False),("122",True)]:
    types.append((name + ("-Bcenter" if flip else "-Acenter") if name == "122" else name,
                  "P8", colored(name,3,flip), colored("P8",4)))
for x,y in product(("P7","114","123","222"), repeat=2):
    types.append((x+"[3A]",y+"[4A]",colored(x,3),colored(y,4)))
assert len(types) == 20

def forest(t1,t2):
    na, nb = 0,7
    g = nx.Graph()
    for t,aa in (t1,t2):
        ren = {}
        for v in sorted(t):
            if v in aa:
                ren[v] = na
                na += 1
            else:
                ren[v] = nb
                nb += 1
        g.update(nx.relabel_nodes(t,ren))
    assert (na,nb) == (7,14)
    E = sorted((max(i,j), min(i,j)) for i,j in g.edges)
    assert len(E) == 12 and all(i >= 7 > j for i,j in E)
    return g,E

# Every ordered shore pair for every two-vertex separator, before seeing a forest.
us, ws = [], []
for s,t in combinations(V,2):
    f = ALL ^ bit[s] ^ bit[t]
    u = (f-1) & f
    while u:
        us.append(u)
        ws.append(f ^ u)
        u = (u-1) & f
U0, W0 = np.array(us,np.int32), np.array(ws,np.int32)
del us,ws
pc = np.array([m.bit_count() for m in range(ALL+1)],np.int16)
su = pc[U0]
au, aw, bu, bw = [pc[z & c] for z,c in
                  [(U0,AM),(W0,AM),(U0,BM),(W0,BM)]]
inU = [(U0 & b) != 0 for b in bit]
inW = [(W0 & b) != 0 for b in bit]

def domains(g,E):
    crossing = np.zeros(U0.size,np.uint8)
    for i,j in E:
        crossing += inU[i] & inW[j]
    good = crossing == 1
    capA = np.zeros(U0.size,np.int16)
    capB = np.zeros_like(capA)
    for i in A:
        r = 4-g.degree(i)  # AA column demand
        good &= ~inW[i] | (r <= 6-au)
        capA += ~inW[i] * np.minimum(r, au-inU[i])
    for i in B:
        r = 4-g.degree(i)  # BB row demand
        good &= ~inU[i] | (r <= 6-bw)
        capB += ~inU[i] * np.minimum(r, bw-inW[i])
    # Disjoint demands on the five AB entries: rows in U, columns in W.
    qu = np.maximum(0, 3*au-capA)
    qw = np.maximum(0, 3*bw-capB)
    qu = np.maximum(qu, np.where(au>0, 3-(7-au-aw), 0))
    qw = np.maximum(qw, np.where(bw>0, 3-(7-bu-bw), 0))
    good &= (qu+qw <= 5) & (qu <= au*(7-bw)) & (qw <= (7-au)*bw)
    D = []
    for i,j in E:
        g.remove_edge(i,j)
        ci = nx.node_connected_component(g,i)
        cj = nx.node_connected_component(g,j)
        g.add_edge(i,j)
        # At each vertex sum(opposite shore size - 1) <= 9 (<= 8 at leaves).
        # Each internal edge of a side consumes 10 across its two incidences.
        mass = lambda c: len(c) + sum(g.degree(v)==1 for v in c)
        lo,hi = 1+mass(ci), 11-mass(cj)
        sel = good & inU[i] & inW[j] & (su>=lo) & (su<=hi)
        D.append((U0[sel], W0[sel]))
    return D

def down_exists(a):
    z = np.zeros(ALL+1,dtype=bool)
    z[a] = True
    for j in V:
        zz = z.reshape(-1,2,1<<j)
        zz[:,1,:] |= zz[:,0,:]
    return z

def prune(E,D):
    while all(len(u) for u,w in D):
        cache = {}
        changed = False
        for k,(i,j) in enumerate(E):
            ok = np.ones(len(D[k][0]),bool)
            for l,(v,w) in enumerate(E):
                if l == k or (i!=v and j!=w):
                    continue
                side = int(i==v)  # same tail: disjoint W; same head: disjoint U
                if (l,side) not in cache:
                    cache[l,side] = down_exists(D[l][side])
                ok &= cache[l,side][ALL ^ D[k][side]]
            if not ok.all():
                D[k] = tuple(x[ok] for x in D[k])
                changed = True
        if not changed:
            break

def solve(g,E,D,deadline):
    pool = IDPool()
    var = {(i,j):pool.id() for i in V for j in V if i!=j and (i<7 or j>=7)}
    clauses = []
    def exact(lits,n):
        clauses.extend(CardEnc.equals(lits,n,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in V:
        exact([p for (r,c),p in var.items() if r==i],3 if i<7 else 4-g.degree(i))
        exact([p for (r,c),p in var.items() if c==i],3 if i>=7 else 4-g.degree(i))
    exact([var[i,j] for i in A for j in B],5)
    for s,t in combinations(V,2):
        clauses.append([var[i,j] for i in A for j in B if s not in (i,j) and t not in (i,j)])
    mem = []
    for k,(uarr,warr) in enumerate(D):
        byU, byW, adj = {},{},{}
        mu,mw = [pool.id() for _ in V],[pool.id() for _ in V]
        mem.append((mu,mw))
        for u,w in zip(uarr.tolist(),warr.tolist()):
            if u not in byU:
                byU[u] = pool.id()
                adj[u] = []
                for i in V:
                    if u & bit[i]:
                        clauses.append([-byU[u],mu[i]])
            if w not in byW:
                byW[w] = pool.id()
                for j in V:
                    if w & bit[j]:
                        clauses.append([-byW[w],mw[j]])
            adj[u].append(byW[w])
        clauses.append(list(byU.values()))
        clauses.extend([-byU[u]]+ws for u,ws in adj.items())
        for (i,j),p in var.items():
            clauses.append([-mu[i],-mw[j],-p])
    for k,(i,j) in enumerate(E):
        for l,(v,w) in enumerate(E[:k]):
            if i==v or j==w:
                ix = int(i==v)
                clauses.extend([-p,-q] for p,q in zip(mem[k][ix],mem[l][ix]))
    with Glucose4(bootstrap_with=clauses) as solver:
        cuts = set()
        models = 0
        while monotonic()<deadline:
            solver.conf_budget(3000)
            ans = solver.solve_limited()
            if ans is None:
                continue
            if ans is False:
                return "UNSAT",models,len(cuts)
            models += 1
            positive = set(solver.get_model())
            H = nx.DiGraph()
            H.add_nodes_from(V)
            H.add_edges_from(E)
            H.add_edges_from(e for e,p in var.items() if p in positive)
            assert all((H.out_degree(v),H.in_degree(v)) ==
                       ((3,4) if v<7 else (4,3)) for v in V)
            counts = []
            add = set()
            for s in deletions:
                h = H.copy()
                h.remove_nodes_from(s)
                cs = list(nx.strongly_connected_components(h))
                counts.append(len(cs))
                if len(cs)>1:
                    for c in cs:
                        other = set(h)-c
                        for left,right in [(c,other),(other,c)]:
                            if not any(j in right for i in left for j in h[i]):
                                add.add(tuple(sorted(var[i,j] for i in left for j in right
                                                     if (i,j) in var)))
            if add:
                assert not add.intersection(cuts)
                for clause in add:
                    solver.add_clause(list(clause))
                cuts.update(add)
                continue
            masks = [sum(bit[j] for j in H[i]) for i in V]
            cert = []
            for i,j in sorted(H.edges):
                h = H.copy()
                h.remove_edge(i,j)
                for s in deletions:
                    if i in s or j in s:
                        continue
                    h2 = h.subgraph(set(V)-set(s))
                    u = {i} | nx.descendants(h2,i)
                    if j not in u:
                        w = set(h2)-u
                        assert [(a,b) for a in u for b in H[a] if b in w]==[(i,j)]
                        cert.append((i,j,sum(bit[a] for a in u),s,sum(bit[a] for a in w)))
                        break
                else:
                    raise AssertionError(("removable",i,j))
            assert len(cert)==49 and counts==[1]*106
            return "HIT",masks,[(H.in_degree(v),H.out_degree(v)) for v in V],counts,cert
    return "UNKNOWN",models,len(cuts)

for ix,(x,y,t1,t2) in enumerate(types):
    if monotonic()-start > 280:
        break
    g,E = forest(t1,t2)
    D = domains(g,E)
    initial = [len(u) for u,w in D]
    prune(E,D)
    final = [len(u) for u,w in D]
    if 0 in final:
        result = ("UNSAT-domain",E[final.index(0)])
    else:
        deadline = min(start+286,monotonic()+max(8,(275-(monotonic()-start))/(20-ix)))
        result = solve(g,E,D,deadline)
    print(ix,x,y,"domains",initial,"pruned",final,"result",result,flush=True)
    if result[0]=="HIT":
        break
```
