```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx
from pysat.solvers import Glucose4

codes = """Gr`HOk
IqMAHGQAW
KqG[ACaCOP?b
KqL?GgAA[CCD
MqGO[@@GO`@A@A?`_
MqCi?CQ?OP?b_OGC_
MpS?HGACOPo_?`OG_
M`hO?DA_PAAOAE@H?
MpS?HGAC[G?PO@AG_
OqGOOM?OH@AAAA@@?OOAB
OqC_Y?@CO@@A@A?`oC@?P
OpOW?Ca?O`@A@B__?GI?`
O`IQP?@?S@GACGAC?`OCI
OqK?KGAGO`@B@??_g?O@B
OpOW?Ca?O`?b__?Og?GO`
OpOW?CA?Ga?b__GOgC?O`
OqG[?CA?O@?bOOGGAAOOQ
OpOW@CACOP?b_?O?_OO@B
OqK?KGAGOP__?`O@??W`@
OqK?GG@G_P___`O@?GG`@""".splitlines()

def ring(L):
    G = nx.Graph()
    G.add_nodes_from(range(2*L))
    for i in range(L):
        G.add_edges_from(((i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)))
    return G

parents = [(s,nx.from_graph6_bytes(s.encode())) for s in codes]
parents += [(f"R{L}",ring(L)) for L in (8,12,16)]
D4 = tuple(sorted({tuple((s*i+k)%4 for i in range(4))
                   for s in (-1,1) for k in range(4)}))
def edge(a,b):
    return min(a,b),max(a,b)

@lru_cache(None)
def representatives(A,B,exchange):
    todo = set(D4)
    reps = []
    while todo:
        p = min(todo)
        orbit = {tuple(b[p[a[i]]] for i in range(4)) for a in A for b in B}
        if exchange:
            orbit |= {tuple(q.index(i) for i in range(4)) for q in orbit}
        todo -= orbit
        reps.append(p)
    return reps

def var(v,k):
    return 8*v+k+1

def fixed(v,mask):
    return [var(v,k)*(1 if mask>>k&1 else -1) for k in range(8)]

def cnf(n,E):
    return ([[var(v,k) for k in sub] for v in range(n)
             for sub in combinations(range(8),6)]
            + [[-var(a,k),-var(b,k)] for a,b in E for k in range(8)])

def extract(solver,n,E):
    pos = set(x for x in solver.get_model() if x>0)
    W = tuple(sum(1<<k for k in [b for b in range(8) if var(v,b) in pos][:3])
              for v in range(n))
    assert all(w.bit_count()==3 for w in W)
    assert all((W[u]&W[v])==0 for u,v in E)
    return W

def rows(W):
    R = tuple(sorted(sum(((W[t]>>k)&1)<<t for t in range(4)) for k in range(8)))
    assert all(sum((r>>t)&1 for r in R)==3 for t in range(4))
    return R

def terminal_colors(R):
    return tuple(sum(((r>>t)&1)<<k for k,r in enumerate(R)) for t in range(4))

@lru_cache(None)
def transform(R,p):
    return tuple(sorted(sum(((r>>i)&1)<<p[i] for i in range(4)) for r in R))

@lru_cache(None)
def coupling(R,S):
    mate = [-1]*8
    def augment(i,seen):
        for j,s in enumerate(S):
            if j not in seen and not (R[i]&s):
                seen.add(j)
                if mate[j]<0 or augment(mate[j],seen):
                    mate[j]=i
                    return True
        return False
    if not all(augment(i,set()) for i in range(8)):
        return None
    assert sorted(mate)==list(range(8)) and all(not (R[i]&S[j]) for j,i in enumerate(mate))
    return tuple(mate)

M = [(3,12),(5,10),(6,9)]
templates = [(1,2,4,8)+M[a]+M[b] for a,b in
             ((0,1),(0,2),(1,2),(0,0),(1,1),(2,2))]
patches = []
for name,G in parents:
    planar,embedding = nx.check_planarity(G)
    assert planar and all(d==3 for _,d in G.degree()) and not any(nx.triangles(G).values())
    autos = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    unseen = {edge(u,v) for u,v in G.edges}
    while unseen:
        u,v = min(unseen)
        unseen -= {edge(f[u],f[v]) for f in autos}
        def after(x,y):
            ns = list(embedding.neighbors_cw_order(x))
            i = ns.index(y)
            return [ns[(i+1)%3],ns[(i+2)%3]]
        T = after(u,v)+after(v,u)
        assert len(set(T))==4
        stab = tuple(sorted({tuple(T.index(f[t]) for t in T) for f in autos
                             if edge(f[u],f[v])==(u,v)}))
        assert set(stab)<=set(D4)
        V = T+sorted(set(G)-set(T)-{u,v})
        index = {x:i for i,x in enumerate(V)}
        E = sorted(edge(index[a],index[b]) for a,b in G.edges if a in index and b in index)
        n = len(V)
        laws = {}
        with Glucose4(bootstrap_with=cnf(n,E)) as solver:
            for R in templates:
                m = terminal_colors(R)
                if any(m[a]&m[b] for a,b in E if a<4 and b<4):
                    continue
                solver.conf_budget(600)
                if solver.solve_limited(assumptions=sum((fixed(i,m[i]) for i in range(4)),[])) is True:
                    W = extract(solver,n,E)
                    assert rows(W)==tuple(sorted(R))
                    laws[rows(W)] = W
            a,b = E[0]
            solver.conf_budget(15000)
            if solver.solve_limited(assumptions=fixed(a,7)+fixed(b,56)) is True:
                W = extract(solver,n,E)
                laws[rows(W)] = W
        patches.append(dict(id=(name,(u,v)),V=V,E=E,n=n,stab=stab,laws=laws))
assert len(patches)==138
print("seeded patch libraries, size histogram:",dict(Counter(len(P["laws"]) for P in patches)),flush=True)

def compatible(P,Q,p):
    for R in P["laws"]:
        U = transform(R,p)
        for S in Q["laws"]:
            if coupling(U,S) is not None:
                return True
    return False

todo = []
total = 0
for i,P in enumerate(patches):
    for j in range(i+1):
        Q = patches[j]
        for p in representatives(P["stab"],Q["stab"],i==j):
            total += 1
            if not compatible(P,Q,p):
                todo.append((i,j,p))
assert total==42338
print("matching classes:",total,"certified by seed laws:",total-len(todo),
      "requiring additional laws:",len(todo),flush=True)

def solve_joint(P,Q,p,budget):
    n = P["n"]
    E = P["E"]+[(n+a,n+b) for a,b in Q["E"]]+[(t,n+p[t]) for t in range(4)]
    N = n+Q["n"]
    with Glucose4(bootstrap_with=cnf(N,E)) as solver:
        solver.conf_budget(budget)
        result = solver.solve_limited(assumptions=fixed(0,7)+fixed(n+p[0],56))
        if result is not True:
            return result
        W = extract(solver,N,E)
    X,Y = W[:n],W[n:]
    P["laws"][rows(X)] = X
    Q["laws"][rows(Y)] = Y
    assert compatible(P,Q,p)
    return X,Y

example = None
for budget in (3000,30000):
    calls = Counter()
    unresolved = []
    for i,j,p in todo:
        P,Q = patches[i],patches[j]
        if compatible(P,Q,p):
            continue
        ans = solve_joint(P,Q,p,budget)
        if isinstance(ans,tuple):
            calls["new joint witness"] += 1
            if example is None:
                X,Y = ans
                example = (P["id"],Q["id"],p,list(zip(P["V"],X)),list(zip(Q["V"],Y)))
        else:
            calls["8-row UNSAT" if ans is False else "budget"] += 1
            unresolved.append((i,j,p))
    todo = [(i,j,p) for i,j,p in unresolved if not compatible(patches[i],patches[j],p)]
    print("conflict budget",budget,"joint SAT calls:",dict(calls),"still unresolved:",len(todo),flush=True)
    if not todo:
        break

# Audit all eight cyclic matchings, including redundant orientations.
full = missed = 0
for i,P in enumerate(patches):
    for j in range(i+1):
        Q = patches[j]
        for p in D4:
            full += 1
            if compatible(P,Q,p):
                continue
            # A representative may only extend after a patch automorphism.
            orbit = {tuple(b[p[a[t]]] for t in range(4)) for a in P["stab"] for b in Q["stab"]}
            if i==j:
                orbit |= {tuple(q.index(t) for t in range(4)) for q in orbit}
            if not any(compatible(P,Q,q) for q in orbit):
                missed += 1
print("final certified classes:",total-len(todo),"/",total,
      "oriented matchings certified:",full-missed,"/",full)
print("final patch library sizes:",dict(Counter(len(P["laws"]) for P in patches)))
print("first additional joint witness (parent/edge on each side, matching, labeled masks on each side; first four vertices are ports):",example)
if todo:
    print("unresolved IDs and matchings:",
          [(patches[i]["id"],patches[j]["id"],p) for i,j,p in todo[:40]])
```
