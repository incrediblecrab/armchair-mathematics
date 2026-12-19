```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog

codes = [
    "Whe?GT?@H??DC??A_G??D?_???g?_O?G???B??OO??__??d",
    "WhdGKC??H?_@?H?C_?G@@?????G_?G??C??H??@G???_?@@",
    "WhdGKC??H?_@?H?C_?G@@?????GC?G??C??H??@G???_?@@",
    "WhdGKC??H?a@?H?C_?G@@?????GC?G??C??H??@G???_?@@",
    "WhdGKC??H?_@?H?C_?G@@?????G_?G?GC??H??@G???_?@@",
    "WhdGKC??H?a@?H?C_?G@@?????GC?GA?C??H??@G???_?@@",
    "WhcGGc@?GCc@@@O?_?K?@?????G@?G??C??H??@G???_?@@",
    "WhcGGc@?GCc@@@O?_?K?@?????G@?G?_C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????I??G??C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????H??G??C??H??@G???_?@@",
    "WhcGGc@?G?_@?`?C__K@@?????I??H??C??H??@G???_?@@",
    "Whe?OKCGG?a@?Q?`GC??E?????G?@G??C??H??@G???_?@@",
    "Wgcs?cAG?@_A?G?Pg??G@A?C?A??GG?OC??_??AG??G???H",
    "Wgcs?cAG?@_A?G?Pg??G@A?C?A??G??OK??_??AG??G???P",
    "Wgcs?cAG?@_A?G?Pg??G@A?C?A??GG?OG??_??AG??C???H",
    "Wgcs?cAG?@_A?G?Pg??G?A?K?A??GG?OG??_??CG??C???H",
]

def integerize(xs):
    xs = [Q(float(x)).limit_denominator(10**7) for x in xs]
    d = math.lcm(*(x.denominator for x in xs))
    return d, [int(d*x) for x in xs]

def augmented(H, F):
    G = H.copy()
    for j,S in enumerate(F, len(H)):
        G.add_edges_from((j,v) for v in S)
    return G

def separator(G):
    sets = list(nx.find_cliques(nx.complement(G)))
    V = np.array([[int(v in I) for v in G] for I in sets])
    r = linprog(-np.ones(len(G)), A_ub=V, b_ub=np.ones(len(V)), method="highs-ds")
    assert r.success
    _, w = integerize(r.x)
    g = math.gcd(*w)
    w = [v//g for v in w]
    W = sum(w)
    M = max(sum(w[v] for v in I) for I in sets)
    assert min(w) >= 0 and 8*M < 3*W
    print("COUNTEREXAMPLE edges", sorted(tuple(sorted(e)) for e in G.edges()),
          "weights", w, "W", W, "M", M, "maximal sets", len(sets), flush=True)

def optimize(A, B):
    k, m = B.shape
    r = linprog([0]*m+[-1], A_ub=np.column_stack((-B, np.ones(k))), b_ub=np.zeros(k),
                A_eq=np.column_stack((A, np.zeros(25))), b_eq=[1]+[3/8]*24, method="highs-ds")
    assert r.success
    support = np.flatnonzero(r.x[:-1] > 0)
    T, pp = integerize(r.x[support])
    assert min(pp) >= 0 and sum(pp) == T
    p = np.array(pp, dtype=object)
    assert np.all(8*(A[1:,support] @ p) == 3*T)
    t = Q(int(min(B[:,support] @ p)), T)
    D, vals = integerize(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    a, b = vals[:25], vals[25:]
    assert min(b) >= 0 and sum(b) == D
    assert np.all(np.array(a,dtype=object) @ A >= np.array(b,dtype=object) @ B)
    assert Q(8*a[0]+3*sum(a[1:]),8*D) == t
    return t, (T, list(zip(support,pp))), (D,a,b)

def small_cover(H,F,t):
    from pysat.solvers import Solver
    from pysat.card import CardEnc,EncType
    from pysat.formula import IDPool
    demand = 8*t
    if demand.denominator != 1:
        return None
    d = int(demand)
    G = augmented(H,F)
    var = lambda v,j: 1+8*v+j
    pool = IDPool(start_from=8*len(G)+1)
    with Solver(name="cadical195") as sat:
        for u,v in G.edges():
            for j in range(8):
                sat.add_clause([-var(u,j),-var(v,j)])
        for v in G:
            lits = [var(v,j) for j in range(8)]
            k = 3 if v < 24 else d
            for z in it.combinations(lits,k+1):
                sat.add_clause([-x for x in z])
            for z in it.combinations(lits,9-k):
                sat.add_clause(list(z))
        for j in range(8):
            lits = [var(v,j) for v in H]
            sat.append_formula(CardEnc.equals(lits,9,vpool=pool,encoding=EncType.seqcounter).clauses)
        u,v = next(iter(H.edges()))
        for j in range(8):
            sat.add_clause([var(u,j) if j<3 else -var(u,j)])
            sat.add_clause([var(v,j) if 3<=j<6 else -var(v,j)])
        sat.conf_budget(30000)
        if sat.solve_limited() is not True:
            return None
        model = set(sat.get_model())
    masks = [sum(1<<v for v in H if var(v,j) in model) for j in range(8)]
    assert all(m.bit_count()==9 and
               all(not(m>>u & m>>v & 1) for u,v in H.edges()) for m in masks)
    assert all(sum((m>>v)&1 for m in masks)==3 for v in H)
    assert min(sum(all(not(m>>v&1) for v in S) for m in masks) for S in F)==d
    return [format(m,"06x") for m in sorted(masks)]

graphs = [nx.from_graph6_bytes(s.encode()) for s in codes]
assert all(not nx.is_isomorphic(G,H) for G,H in it.combinations(graphs,2))
cnt = Counter()
records = []
for i,H in enumerate(graphs,1):
    assert nx.is_connected(H) and nx.check_planarity(H)[0] and not any(nx.triangles(H).values())
    assert len(H)==24 and max(dict(H.degree()).values())==3
    ports = [v for v in H if H.degree(v)==2]
    allsets = list(nx.find_cliques(nx.complement(H)))
    assert max(map(len,allsets))==9
    masks = sorted(sum(1<<v for v in I) for I in allsets if len(I)==9)
    A = np.array([[1]*len(masks)]+[[(m>>v)&1 for m in masks] for v in range(24)])
    singles = [S for k in (2,3) for S in it.combinations(ports,k)
               if not any(H.has_edge(*e) for e in it.combinations(S,2))
               and nx.check_planarity(augmented(H,[S]))[0]]
    out = []
    for k in range(1,len(ports)//2+1):
        for F in it.combinations(singles,k):
            if sum(map(len,F))!=len(set(it.chain.from_iterable(F))):
                continue
            G = augmented(H,F)
            if not nx.check_planarity(G)[0]:
                continue
            assert not any(nx.triangles(G).values()) and max(dict(G.degree()).values())==3
            sm = [sum(1<<v for v in S) for S in F]
            B = np.array([[int(not(m&s)) for m in masks] for s in sm])
            t, (T,pp), dual = optimize(A,B)
            cnt[k, str(t)] += 1
            out.append((F,str(t)))
            if t<Q(3,8):
                separator(G)
            records.append((i,F,t,T,[(format(masks[j],"06x"),p) for j,p in pp],dual))
    print("CORE",i,"ports",len(ports),"maximum sets",len(masks),"families and exact maximin",out,flush=True)
print("HISTOGRAM", sorted(cnt.items()), flush=True)
if records:
    worst = min(z[2] for z in records)
    for i,F,t,T,pp,dual in records:
        cover = small_cover(graphs[i-1],F,t)
        print("CERT",i,F,"t",t,"eight masks" if cover else "rational support",
              cover if cover else (T,pp),flush=True)
        if t==worst or len(F)>1:
            print("DUAL",i,F,"(denominator, [constant, vertex coefficients], neighborhood multipliers)",
                  dual,flush=True)
```
