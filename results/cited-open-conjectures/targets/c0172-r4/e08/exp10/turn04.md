```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

# Try to classify the capped output exactly at arbitrary depth. A sufficient
# transfer exports an already-satisfied rim, importing any proper pentagon
# tuple from the preceding disk. Test even arbitrary subsets of marked faces.
def norm(t):
    d = {}
    return tuple(d.setdefault(c, len(d)) for c in t)

def turns(t):
    return [tuple(t[(j+s*i)%5] for i in range(5))
            for j in range(5) for s in (-1, 1)]

def capok(t):
    return len(set(t[:3])) == len(set(t[2:])) == 3

T = sorted({norm(t) for t in product(range(4), repeat=5)
            if all(t[i] != t[i-1] for i in range(5)) or any(map(capok, turns(t)))})
print("Proper induction patterns plus all cap orientations:", len(T), flush=True)

def barrel(k):
    G = nx.Graph()
    for i in range(k):
        a,b,j = 1+i,1+k+i,(i+1)%k
        G.add_edges_from([(0,a),(a,1+j),(b,1+k+j),(2*k+1,b),(a,b),(1+j,b)])
    return G

def certify(G, I, O, F, t, limit=120):
    # Markings outside A are impossible: a center would see repeated
    # prescribed colors. Search for a cover of every subset of A.
    fixed = dict(zip(O,t))
    A = [f for f in F if len({fixed[v] for v in f if v in fixed})
         == sum(v in fixed for v in f)]
    n, h = max(G)+1, len(A)
    pairs = list(combinations(range(4),2))
    def x(v,c): return 1+4*v+c
    def mark(j): return 4*n+1+j
    strict = 4*n+1+h
    required = sorted(set(G)-set(I))
    inc = {v:[j for j,f in enumerate(A) if v in f] for v in required}
    cnf = [[x(v,c)] for v,c in fixed.items()]
    for v in G:
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,c),-x(v,d)] for c,d in pairs)
    for i,v in enumerate(I):
        cnf.extend([-x(v,c),-x(I[i-1],c)] for c in range(4))
    for j,f in enumerate(A):
        for v,w in combinations(f,2):
            cnf.extend([-mark(j),-x(v,c),-x(w,c)] for c in range(4))
    for v in required:
        assert len(G[v]) >= 3
        for p in pairs:
            N = [x(w,c) for w in G[v] for c in p]
            cnf.extend([[-strict]+N, N+[mark(j) for j in inc[v]]])

    # The second SAT instance asks for an uncovered marking. Its variables
    # 1..h select faces; z(v) means no selected face touches v.
    def z(v): return h+1+v
    mc = []
    for v in required:
        js = [1+j for j in inc[v]]
        mc.append([z(v)]+js)
        mc.extend([-z(v),-j] for j in js)
    with Minisat22(bootstrap_with=cnf) as colors, Minisat22(bootstrap_with=mc) as masks:
        def phi():
            model = set(colors.get_model())
            return {v:next(c for c in range(4) if x(v,c) in model) for v in G}
        def defects(p):
            bad = [j for j,f in enumerate(A) if len({p[v] for v in f}) != 3]
            need = [v for v in required if len({p[w] for w in G[v]}) < 3]
            assert all(p[v] != p[I[i-1]] for i,v in enumerate(I))
            return bad, need
        if colors.solve(assumptions=[strict]+[mark(j) for j in range(h)]):
            assert defects(phi()) == ([],[])
            return 'universal', 1, h, ()
        k = 0
        while masks.solve():
            model = set(masks.get_model())
            M = {j for j in range(h) if j+1 in model}
            if k >= limit:
                return 'limit', k, h, tuple(A[j] for j in sorted(M))
            if not colors.solve(assumptions=[-strict]+[
                    mark(j) if j in M else -mark(j) for j in range(h)]):
                return 'blocked-strong', k, h, tuple(A[j] for j in sorted(M))
            bad, need = defects(phi())
            assert M.isdisjoint(bad) and all(M.intersection(inc[v]) for v in need)
            # Exclude precisely the markings covered by THIS coloring:
            # every selected face rainbow, every deficient vertex touched.
            masks.add_clause([j+1 for j in bad]+[z(v) for v in need])
            k += 1
        return 'cover', k, h, ()

def check(name,P):
    ok,E = nx.check_planarity(P)
    assert ok and nx.node_connectivity(P)==5 and len(P.edges)==3*len(P)-6
    seen = set()
    F = sorted(tuple(sorted(E.traverse_face(u,v,seen))) for u in E for v in E[u]
               if (u,v) not in seen)
    assert all(len(f)==3 for f in F)
    R = {v:min(turns(list(E.neighbors_cw_order(v)))) for v in P if P.degree(v)==5}
    autos = list(nx.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
    pieces = [(-1,o) for o in R if min(a[o] for a in autos)==o]
    pieces += [(i,o) for i in R for o in R if nx.shortest_path_length(P,i,o)>=3
               and min((a[i],a[o]) for a in autos)==(i,o)]
    hist, totals, examples = Counter(), Counter(), {}
    maxcover = (0,)
    for i,o in pieces:
        I,O = R.get(i,()),R[o]
        tag = 'seed' if not I else 'layer'
        G = P.subgraph(set(P)-{i,o})
        ff = [f for f in F if i not in f and o not in f]
        for t in T:
            status,k,h,M = certify(G,I,O,ff,t)
            hist[tag,status] += 1
            if status in ('universal','cover'):
                totals[tag] += 2**h
                maxcover = max(maxcover,(k,i,o,t))
            else:
                examples.setdefault((tag,status),(i,o,I,O,''.join(map(str,t)),M))
    print(name, "hole orbits", pieces, "pattern tests", sorted(hist.items()),
          "certified (pattern, admissible marking) counts", sorted(totals.items()),
          "largest witness cover (size, holes, pattern)",maxcover, flush=True)
    for key,ex in examples.items():
        print("Unresolved strong transfer, not a counterexample:",name,key,ex,flush=True)

for k in range(5,10):
    check('barrel'+str(k),barrel(k))
g6 = 'QhfBKWFAWD`B?bA@b?GCFK_Nw??'
check(g6,nx.from_graph6_bytes(g6.encode()))
```
