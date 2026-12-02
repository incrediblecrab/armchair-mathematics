```python
from itertools import permutations, product, combinations, islice
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def ed(u,v): return tuple(sorted((u,v)))
Q = nx.petersen_graph()
L = nx.line_graph(Q)
e0 = next(e for e in L if ed(*e)==(0,1))
D = nx.single_source_shortest_path_length(L,e0)
blocks, norm = {}, {}
for t in (0,2,3):
    B = Q.copy()
    if t:
        f = min(ed(*e) for e in L if D[e]==t)
        B.remove_edges_from([e0,f])
    else:
        B.remove_nodes_from(e0)
    B = nx.convert_node_labels_to_integers(B,ordering="sorted")
    ports = tuple(v for v,d in B.degree if d==2)
    assert len(ports)==4
    aut = list(nx.isomorphism.GraphMatcher(B,B).isomorphisms_iter())
    norm[t] = {p:min(tuple(a[v] for v in p) for a in aut)
               for p in permutations(ports)}
    blocks[t] = B

# A port order is (left top, left bottom, right top, right bottom).
# Quotient by block automorphisms and simultaneous swaps on either end of each link.
def templates(ts):
    opts = [sorted(set(norm[t].values())) for t in ts]
    seen = set()
    for ps in product(*opts):
        if ps in seen: continue
        for flips in product((0,1), repeat=5):
            q = []
            for i,(p,t) in enumerate(zip(ps,ts)):
                a,b = flips[i-1],flips[i]
                q.append(norm[t][p[a],p[1-a],p[2+b],p[3-b]])
            seen.add(tuple(q))
        yield ps

def assemble(ts, ps):
    G = nx.Graph()
    offset = 0
    links = []
    for t,p in zip(ts,ps):
        B = blocks[t]
        G.add_edges_from((offset+u,offset+v) for u,v in B.edges())
        links.append(tuple(offset+v for v in p))
        offset += len(B)
    for i,p in enumerate(links):
        G.add_edges_from(zip(p[2:],links[(i+1)%5][:2]))
    return G

def scan(G):
    adj = [sorted(G[u]) for u in range(len(G))]
    mask = [sum(1<<v for v in row) for row in adj]
    mate = [-1]*len(G)
    best = [100,None,None]
    def visit(rem):
        if best[0]<4: return
        if rem:
            b = rem & -rem
            u = b.bit_length()-1
            r = mask[u]&rem
            while r and best[0]>=4:
                f = r & -r
                r -= f
                v = f.bit_length()-1
                mate[u],mate[v] = v,u
                visit(rem ^ b ^ f)
            return
        unseen = (1<<len(G))-1
        cs = []
        while unseen:
            u = (unseen & -unseen).bit_length()-1
            prev = mate[u]
            c = []
            while unseen & (1<<u):
                c.append(u)
                unseen ^= 1<<u
                x,y,z = adj[u]
                w = x if x!=prev and x!=mate[u] else y if y!=prev and y!=mate[u] else z
                prev,u = u,w
            cs.append(c)
        k = sum(len(c)%2 for c in cs)
        if k<best[0]: best[:] = [k,mate[:],cs]
    visit((1<<len(G))-1)
    return best

def coloring(G,mate,cs):
    E = sorted(ed(*e) for e in G.edges())
    near = {(e,f) for e,f in combinations(E,2) if set(e)&set(f)
            or any(G.has_edge(u,v) for u in e for v in f)}
    def solve(R,nord):
        k = nord+4
        R = sorted(R)
        idx = {e:i for i,e in enumerate(R)}
        def var(e,c): return 1+k*idx[e]+c
        with Solver(name='g3') as s:
            for e in R:
                row = [var(e,c) for c in range(k)]
                s.add_clause(row)
                for x,y in combinations(row,2): s.add_clause([-x,-y])
            for e,f in near:
                if e in idx and f in idx:
                    for c in range(0 if set(e)&set(f) else nord,k):
                        s.add_clause([-var(e,c),-var(f,c)])
            if not s.solve(): return None
            m = set(s.get_model())
            return {e:next(c for c in range(k) if var(e,c) in m) for e in R}
    P = {ed(i,v) for i,v in enumerate(mate)}
    C = [[ed(v,c[(i+1)%len(c)]) for i,v in enumerate(c)] for c in cs]
    for trial,b in enumerate(islice(product(*(c for c in C if len(c)%2)),64),1):
        col = solve(P|set(b),0)
        if col is None: continue
        col = {e:k+2 for e,k in col.items()}
        for c in C:
            if len(c)%2:
                i = next(i for i,e in enumerate(c) if e in b)
                c = c[i+1:]+c[:i]
            col.update({e:i%2 for i,e in enumerate(c)})
        break
    else:
        col = solve(E,2)
        trial = 0
        if col is None: return trial,'UNSAT not proof-checked'
    assert set(col)==set(E)
    for k in range(6):
        F = {e for e in E if col[e]==k}
        U = {v for e in F for v in e}
        assert len(U)==2*len(F)
        assert k<2 or G.subgraph(U).number_of_edges()==len(F)
    return trial,''.join(str(col[e]) for e in E)

def nontrivial(G):
    # With no smaller cut, a 3-cut is trivial iff its three edges share a vertex.
    if min(map(len,nx.minimum_cycle_basis(G)))<5: return False
    E = list(G.edges())
    for i,e in enumerate(E):
        H = G.copy()
        H.remove_edge(*e)
        if not nx.is_connected(H) or next(nx.bridges(H),None) is not None: return False
        for f in E[i+1:]:
            H.remove_edge(*f)
            if any(not (set(e)&set(f)&set(b)) for b in nx.bridges(H)): return False
            H.add_edge(*f)
    return True

def invariant(G):
    # Exact rooted distance profiles used only as a necessary isomorphism test.
    return tuple(sorted(tuple(sorted(Counter(dx.values()).items()))
                        for _,dx in nx.all_pairs_shortest_path_length(G)))

buckets = {}
counts = Counter()
for a,b in ((2,2),(2,3),(3,3)):
    for ts in ((a,b,0,0,0),(a,0,b,0,0)):
        for ps in templates(ts):
            counts['templates']+=1
            G = assemble(ts,ps)
            o,m,c = scan(G)
            if o!=4: continue
            counts['oddness4 templates']+=1
            key = invariant(G)
            bucket = buckets.setdefault(key,[])
            if any(nx.is_isomorphic(G,F) for F in bucket): continue
            bucket.append(G)
            if not nontrivial(G):
                counts['excluded isotypes']+=1
                continue
            counts['qualified isotypes']+=1
            trial,col = coloring(G,m,c)
            counts['trial '+str(trial)]+=1
            print('W',counts['qualified isotypes'],ts,ps,'trial',trial,
                  nx.to_graph6_bytes(G,nodes=sorted(G),header=False).strip().decode(),
                  col,flush=True)
        print('finished',ts,dict(counts),flush=True)
```
