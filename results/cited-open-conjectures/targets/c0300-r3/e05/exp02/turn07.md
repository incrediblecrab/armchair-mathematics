```python
from collections import Counter
from itertools import combinations
import networkx as nx
from pysat.solvers import Minisat22

G = nx.from_graph6_bytes(b"OqMB?KO?G@?A?B?@?AO?B")
n = len(G)
E = sorted(tuple(sorted(e)) for e in G.edges())
autos = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
remaining = {d for d in combinations(E,3) if len(set(sum(d,()))) == 6}
chosen = ((0,1),(3,8),(10,12))
chosen_config = (((3,10),(8,12)),(0,1))
palette = [s for s in range(256) if s.bit_count()==3]

def matchings(t):
    if not t:
        yield ()
    for i in range(1,len(t)):
        for m in matchings(t[1:i]+t[i+1:]):
            yield ((t[0],t[i]),)+m

def certificate8(H,lo,hi):
    def x(v,i):
        return 1+8*v+i
    clauses = []
    top = 8*n
    for v in H:
        xs = [x(v,i) for i in range(8)]
        clauses.extend([-j for j in c] for c in combinations(xs,4))
        clauses.extend(list(c) for c in combinations(xs,6))
    for u,v in H.edges():
        clauses.extend([-x(u,i),-x(v,i)] for i in range(8))
    # Fix the colors of the endpoints of one surviving edge up to permutation.
    u,v = min(H.edges())
    clauses.extend([[x(u,i)] for i in (0,1,2)])
    clauses.extend([[x(v,i)] for i in (3,4,5)])
    for u,v in sorted(lo):
        w = list(range(top+1,top+9))
        top += 8
        clauses.append(w)
        for i,j in enumerate(w):
            clauses.extend(([-j,x(u,i)],[-j,x(v,i)]))
    for u,v in sorted(hi):
        if H.has_edge(u,v):
            continue
        for c in combinations(range(8),3):
            clauses.append([-x(u,i) for i in c]+[-x(v,i) for i in c])
    with Minisat22(bootstrap_with=clauses) as solver:
        solver.conf_budget(30000)
        ok = solver.solve_limited()
        if ok is not True:
            return ("UNSAT" if ok is False else "budget"),None
        pos = set(solver.get_model())
    m = [sum(1<<i for i in range(8) if x(v,i) in pos) for v in range(n)]
    assert all(t.bit_count()==3 for t in m)
    assert all(not m[u]&m[v] for u,v in H.edges())
    assert all((m[u]&m[v]).bit_count()>=1 for u,v in lo)
    assert all((m[u]&m[v]).bit_count()<=2 for u,v in hi)
    return "verified",m

hist = Counter()
certs = Counter()
examples = {}
proof_examples = {}
while remaining:
    d = min(remaining)
    orb = {tuple(sorted(tuple(sorted((f[u],f[v]))) for u,v in d)) for f in autos}
    remaining -= orb
    H = G.copy()
    H.remove_edges_from(d)
    terms = tuple(sorted(sum(d,())))
    configs = []
    for m in matchings(terms):
        K = H.copy()
        K.add_edges_from(m)
        if nx.check_planarity(K)[0]:
            for j in range(3):
                short = m[:j]+m[j+1:]
                if not any(H.has_edge(*e) for e in short):
                    configs.append((short,m[j]))
    lo = {e for short,long in configs for e in short}
    hi = {long for short,long in configs}
    status,colors = certificate8(H,lo,hi)
    certs[status,"hosts"] += len(orb)
    certs[status,"configurations"] += len(orb)*len(configs)

    nb = [sum(1<<u for u in H[v]) for v in H]
    cycles = set()
    for c in combinations(range(n),5):
        b = sum(1<<v for v in c)
        if all((nb[v]&b).bit_count()==2 for v in c):
            cycles.add(b)
    forced = {}
    for u,v in lo:
        for b in sorted(cycles):
            r = b & ~(nb[u]|nb[v])
            # With both terminals selected, at most one vertex of this
            # 5-cycle can be selected. Without that condition, at most two.
            if all(not ((r & ~(nb[i]|(1<<i)))) for i in range(n) if r>>i&1):
                forced[2,(u,v)] = b
                break
    for u,v in hi:
        if H.has_edge(u,v):
            continue
        for b in sorted(cycles):
            if b>>u&1 or not b>>v&1:
                continue
            t = b|(1<<u)
            if t^(1<<v) in cycles:
                # The six-vertex union loses a vertex to become a 5-cycle
                # on deleting either terminal. Thus |I in union| <= 2+1_uv.
                forced[3,(u,v)] = t
                break
    for short,long in configs:
        active = [k for k in [(2,e) for e in short]+[(3,long)] if k in forced]
        hist[tuple(k[0] for k in active)] += len(orb)
        for k in active:
            proof_examples.setdefault(k[0],(d,k,tuple(v for v in H if forced[k]>>v&1)))
    if d == chosen and colors is not None:
        short,long = chosen_config
        assert chosen_config in configs
        ext = colors[:]
        for u,v in short:
            ext.append(next(s for s in palette if not s&(colors[u]|colors[v])))
        u,v = long
        a,b = next((a,b) for a in palette for b in palette
                   if not ((a&colors[u])|(b&colors[v])|(a&b)))
        ext += [a,b]
        new_edges = [(3,16),(16,10),(8,17),(17,12),(0,18),(18,19),(19,1)]
        assert all(not ext[i]&ext[j] for i,j in list(H.edges())+new_edges)
        examples["explicit 20-vertex completion"] = (
            d, new_edges, ext, [(colors[u]&colors[v]).bit_count() for u,v in short+(long,)],
            [v for v in H if forced[2,(8,12)]>>v&1])
print("uniform eight-outcome universal host certificates (labeled counts):",dict(certs))
print("configuration counts by lengths pinned by elementary 5-cycle witnesses:",dict(hist))
print("structural proof examples (deletions, marked pair with length, witness vertices):",proof_examples)
print("example (deletions, inserted edges, 8-color masks by vertex, overlap counts, upper-bound cycle):",
      examples)
```
