```python
from itertools import product, combinations, permutations
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4

R = (1, 1, 2, 3)
words = [w for w in product(range(4), repeat=5)
         if all(w[i] != w[j] or min(j-i, 5-j+i) > R[w[i]]
                for i,j in combinations(range(5), 2))]
assert len(words) == 80

def lift(P):
    n = len(P[0])
    g = nx.Graph()
    for r in range(2*n):
        g.add_edges_from((5*r+j, 5*r+(j+1)%5) for j in range(5))
    for j,p in enumerate(P):
        g.add_edges_from((5*t+j, 5*(n+u)+3*j%5) for t,u in enumerate(p))
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree)
    return g

def sp(m,a):
    h = tuple(range(m+1))
    return ((m,)+h[1:m]+(0,),) + tuple(
        tuple((t+k)%m for t in range(m))+(m,) for k in a)

def dist(g):
    return dict(nx.all_pairs_shortest_path_length(g))

def x(v,c):
    return 4*v+c+1

def cnf(g,D):
    clauses = []
    for v in g:
        clauses.append([x(v,c) for c in range(4)])
        clauses.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
    for u,v in combinations(g,2):
        clauses.extend([-x(u,c),-x(v,c)] for c,r in enumerate(R) if D[u][v] <= r)
    return clauses

# All possible colourings of the added Petersen-minus-one-spoke lobe.
H = lift(((0,),)*5)
H.remove_edge(0,5)
DH = dist(H)
local = [a+b for a in words for b in words if
         all(a[i] != b[j] or DH[i][5+j] > R[a[i]]
             for i in range(5) for j in range(5))]
assert all(all(w[i] != w[j] or DH[i][j] > R[w[i]]
               for i,j in combinations(range(10),2)) for w in local)
def signature(w):
    return tuple(min([r]+[DH[t][i] for i,c in enumerate(w) if c == k])
                 for t in (0,5) for k,r in enumerate(R))
profiles = set(map(signature,local))
def le(a,b):
    return all(i <= j for i,j in zip(a,b))
maximal = sorted(a for a in profiles if not any(a != b and le(a,b) for b in profiles))
print("PETERSEN-MINUS-SPOKE",len(local),"word pairs;",len(profiles),
      "profiles;",len(maximal),"maximal",flush=True)

# Forget the sheet presentation: test whether a seam side can replace
# Petersen-minus-an-edge for EVERY profile, not just for a fortunate partner.
def dominates(h,term):
    D = dist(h)
    assert D[term[0]][term[1]] >= 2
    with Glucose4(bootstrap_with=cnf(h,D)) as s:
        for p in maximal:
            assumptions = {-x(v,c) for j,t in enumerate(term)
                           for c in range(4) for v in h if D[t][v] < p[4*j+c]}
            if not s.solve(assumptions=sorted(assumptions)):
                return False
    return True

for m in (2,3,5):
    hist, common = Counter(), set(local)
    first = {}
    for a in product(range(m), repeat=4):
        if 0 not in a or not any(a):
            continue
        g = lift(sp(m,a))
        V = list(range(5*m,5*m+5)) + list(range(10*m+5,10*m+10))
        seen = set()
        with Glucose4(bootstrap_with=cnf(g,dist(g))) as s:
            for w in local:
                if s.solve(assumptions=[x(v,c) for v,c in zip(V,w)]):
                    seen.add(w)
        hist[len(seen)] += 1
        common &= seen
        first.setdefault(len(seen),a)
    print("SPLICE",m,"extension counts over labelled shifts",sorted(hist.items()),
          "first parameters",first,"common",len(common),
          "common example",min(common,default=None),flush=True)

reps = {
"S2":"0001 0011 0110 0111",
"S3":"0001 0011 0012 0110 0111 0112 0120 0121 0122",
"S5":"0001 0011 0012 0013 0014 0110 0111 0112 0113 0114 0120 0121 0122 0123 0124 0131 0132 0133 0134 0140 0141 0142 0143 0144",
"F4":"01234 01243 01324","P5":"00012","T5":"01234 01243"}
q4 = [tuple((t+k)%4 for t in range(4)) for k in range(4)]+[(1,0,2,3)]
q5 = [tuple(range(5)),(1,2,3,4,0),(1,0,3,4,2)]
qt = [tuple((j+1)%5 if t == j else j if t == (j+1)%5 else t
            for t in range(5)) for j in range(5)]
for fam,pars in reps.items():
    hist = Counter()
    for par in pars.split():
        a = tuple(map(int,par))
        P = sp(int(fam[1]),a) if fam[0]=="S" else tuple(
            {"F4":q4,"P5":q5,"T5":qt}[fam][k] for k in a)
        g = lift(P)
        assert not list(nx.bridges(g))
        cuts = []
        for e in list(g.edges):
            g.remove_edge(*e)
            cuts.extend((e,f) for f in nx.bridges(g) if tuple(sorted(e)) < tuple(sorted(f)))
            g.add_edge(*e)
        good = []
        for (u,v),(s,t) in cuts:
            g.remove_edges_from([(u,v),(s,t)])
            U = nx.node_connected_component(g,u)
            if t in U: s,t = t,s
            assert s in U and t not in U and v not in U
            V = set(g)-U
            if dominates(g.subgraph(U),(u,s)) and dominates(g.subgraph(V),(v,t)):
                good.append(tuple(sorted((len(U),len(V)))))
            g.add_edges_from([(u,v),(s,t)])
        hist[(len(cuts),len(good))] += 1
        if cuts and not good:
            print("NO PETERSEN-PROFILE DOMINATING SEAM",fam,par,flush=True)
    print("SEAM AUDIT",fam,"(all two-edge cuts, cuts with both sides dominating) -> reps",
          sorted(hist.items()),flush=True)
```
