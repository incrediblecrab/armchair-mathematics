```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import inf, lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

def prism():
    g = nx.empty_graph(6)
    edges = [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)]
    for (u,v), L in zip(edges, [3,3,3,3,2,2,1,1,2]):
        j = len(g)
        nx.add_path(g, [u, *range(j,j+L-1), v])
    return g

def nested_one():
    g = nx.path_graph(3)                    # a=0, b=2
    nx.add_path(g, [0,3,4,5,6,7])           # five edges to x=7
    g.add_edges_from((u,v) for u in (2,7) for v in (8,9))
    nx.add_path(g, [8,10,11,12,13,14,15,9])
    return g

P = prism()
pieces = {"P": P, "P-34": P.copy(), "P-4h": P.copy(), "N1": nested_one()}
pieces["P-34"].remove_edge(3,4)
pieces["P-4h"].remove_edge(4,16)

def odd_girth(g):
    cover = nx.Graph()
    for u,v in g.edges():
        for i in (0,1):
            cover.add_edge((u,i),(v,1-i))
    return min((nx.single_source_shortest_path_length(cover,(v,0)).get((v,1),inf)
                for v in g), default=inf)

def columns(g):
    adj = [sum(1<<j for j in g[i]) for i in range(len(g))]
    masks = [0]
    for i,nb in enumerate(adj):
        masks += [s | (1<<i) for s in masks if not s & nb]
    s = np.array(masks, dtype=np.int64)
    M = np.vstack([np.ones(len(s),dtype=np.int64),
                   (s >> np.arange(len(g))[:,None]) & 1])
    return M

def integerize(values):
    f = [Q(float(x)).limit_denominator(10**6) for x in values]
    d = lcm(*(x.denominator for x in f))
    return d, np.array([int(d*x) for x in f], dtype=object)

def exact_min(M, Ms, b, c):
    r = linprog(c, A_eq=Ms, b_eq=b, bounds=(0,None), method="highs-ds")
    assert r.success, r.message
    idx = np.flatnonzero(r.x > 1e-10)
    p,x = integerize(r.x[idx])
    q,y = integerize(r.eqlin.marginals)
    assert min(x)>=0 and np.all(M[:,idx] @ x == p*b.astype(object))
    assert np.all(y @ M <= q*c.astype(object))
    val = Q(int(c[idx] @ x), p)
    assert val == Q(int(y @ b), q)
    return val

def hist(xs):
    return " ".join(f"{x}:{n}" for x,n in sorted(Counter(xs).items()))

left, right = [], []
for name,g in pieces.items():
    og = odd_girth(g)
    assert og >= 9 and nx.check_planarity(g)[0]
    M = columns(g)
    Ms = csc_matrix(M)
    b = np.array([7]+[3]*len(g))
    autos = list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    unseen = set(combinations(range(len(g)),2))
    rows = []
    solved = 0
    while unseen:
        u,v = min(unseen)
        orb = {tuple(sorted((p[u],p[v]))) for p in autos}
        unseen -= orb
        augmented = g.copy()
        augmented.add_edge(u,v)
        if not nx.check_planarity(augmented)[0]:
            continue
        solved += 1
        joint = M[1+u]*M[1+v]
        dlo = 3 + exact_min(M,Ms,b,-joint)
        dhi = 3 - exact_min(M,Ms,b,joint)
        assert 0 <= dlo <= dhi <= 3
        oddpath = min((len(p)-1 for p in nx.all_simple_paths(g,u,v) if len(p)%2==0),
                      default=inf)
        # A new common neighbor closes precisely the relevant right-side paths.
        check = g.copy()
        check.add_edges_from([(u,len(g)),(v,len(g))])
        assert (odd_girth(check)>=9) == (oddpath>=7)
        for pair in sorted(orb):
            rows.append((pair,dlo,dhi,oddpath))
            left.append((name,pair,dhi))
            if oddpath >= 7:
                right.append((name,pair,dlo))
    print(name, "n",len(g),"odd girth",og,"independent sets",M.shape[1],
          "cofacial pairs/orbits",len(rows),solved, flush=True)
    print("  all left max D:",hist(hi for _,_,hi,_ in rows),
          "; admissible right min D:",hist(lo for _,lo,_,o in rows if o>=7),
          flush=True)

# The pieces attach on opposite sides of b-c-x-d-b. Any cycle meeting
# both the left piece and the join uses >=1+5+2=8 edges, hence if odd >=9.
# Swapping the two terminals within either pair does not affect the test.
bad = []
gaps = Counter()
for L,ab,hi in left:
    for R,cd,lo in right:
        gap = min(1,hi)-lo
        gaps[gap] += 1
        if gap < 0:
            bad.append((L,ab,R,cd,str(hi),str(lo)))
print("ordered piece/pair choices",len(left)*len(right),"exact slack histogram",
      [(str(v),n) for v,n in sorted(gaps.items())])
print("infeasible",len(bad),"first ten",bad[:10])
```
