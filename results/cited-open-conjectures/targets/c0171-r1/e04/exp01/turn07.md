```python
from collections import Counter
from functools import lru_cache
from math import isqrt
from random import Random
import networkx as nx
import sympy as sp

# Target the large-degree-ratio case where several false twins cannot
# all have witnesses. Replace each vertex i of a base graph by a
# nonempty independent bag of size a_i, and each edge by a complete join.
# At radius >=3 a member of a repeated bag cannot be uniquely farthest:
# outside vertices see all copies equally, and two copies are distance 2.
#
# Claim: if the BASE has maximum degree <=4, deletion of ANY one copy
# from a maximum bag of size M>=2 strictly decreases R. No bound on
# the degree ratio of the expanded graph is assumed.
#
# Let v be that copy, D its degree, j its neighboring bags, and d_j the
# expanded degree in bag j. Then M<=d_j<=4M. Each neighbor u in bag j
# has M-1 other neighbors of degree D. Its remaining neighbors all have
# degree >=a_j. The fraction alpha_j=(M-1)/(d_j-1) is >=1/7.
M = sp.symbols("M", integer=True, positive=True)
assert sp.factor(7*(M-1)-(4*M-1)) == 3*(M-2)
#
# The AM-GM deletion charge at u is at most 1/(2 sqrt(d_j)) times the
# mean inverse square root degree of its surviving neighbors.
# Put p_j=sqrt(a_j/D), c_j=sqrt(4M/d_j), so sum p_j^2=1, 1<=c_j<=2.
# After factoring out sqrt(D)/(14 sqrt(4M)), the deletion gain is
# bounded below by sum c_j (13 p_j^2 - 6 p_j). Here alpha_j can be
# replaced by 1/7 since the coefficient of alpha_j is p_j-p_j^2>=0.
p,c,alpha = sp.symbols("p c alpha", real=True)
term = p*p - (alpha*p*p+(1-alpha)*p)/2
assert sp.expand(14*term.subs(alpha,sp.Rational(1,7))-(13*p*p-6*p)) == 0
lam = sp.Rational(2,3)
square = 13*(c-lam)*(p-3*c/(13*(c-lam)))**2
assert sp.cancel(c*(13*p*p-6*p)-13*lam*p*p+
                 9*c*c/(13*(c-lam))-square) == 0
assert sp.factor(c*c-3*(c-lam)) == (c-2)*(c-1)
# c^2/(c-lambda)<=3 on [1,2], and there are at most four terms.
margin = 13*lam-4*sp.Rational(27,13)
assert margin == sp.Rational(14,39)
print("Universal strict gain: R(G)-R(G-v) >= sqrt(D)/(39 sqrt(4M)).")
print("Thus deleting maximum-bag copies down to the base strictly lowers R; "
      "for base radius >=3 it preserves every surviving eccentricity.")

def types(B,a):
    d = [sum(a[j] for j in B[i]) for i in B]
    C = Counter()
    for i,j in B.edges():
        C[tuple(sorted((d[i],d[j])))]+=a[i]*a[j]
    return C

def exact(C):
    return sum(k/sp.sqrt(x*y) for (x,y),k in C.items())

P = 1 << 100
@lru_cache(None)
def unit(q):
    return isqrt(P*P//q)

def sign(C):
    z = sum(k*unit(x*y) for (x,y),k in C.items())
    lo = z+sum(min(k,0) for k in C.values())
    hi = z+sum(max(k,0) for k in C.values())
    if lo>0 or hi<0:
        return 1 if lo>0 else -1
    return int(sp.sign(sp.simplify(exact(C))))

def diff(B,a,i):
    b = a.copy()
    b[i]-=1
    C = types(B,a)
    C.subtract(types(B,b))
    return C

# Include the irregular paired base from turn 2: its pairing is NOT an
# automorphism. Test all maximum bags, not just an advantageous choice.
edges = [(0,5),(0,7),(0,9),(1,3),(1,4),(1,6),(1,8),(2,4),(2,7),
         (2,8),(3,5),(3,6),(3,9),(4,7),(4,9),(5,6),(5,8),(6,8),(7,9)]
B0=nx.Graph()
B0.add_nodes_from(range(10))
B0.add_edges_from(edges)
bases=[nx.cycle_graph(14),nx.circular_ladder_graph(8),B0,
       nx.grid_2d_graph(5,6),nx.hypercube_graph(4)]
rng=Random(471937)
tests=large=graphs=0
for raw in bases:
    B=nx.convert_node_labels_to_integers(raw)
    n=len(B)
    assert max(dict(B.degree()).values())<=4 and nx.radius(B)>=3
    for _ in range(125):
        a=[rng.choice((1,1,1,2,3,7,31,255)) for i in B]
        if max(a)==1:
            continue
        graphs+=1
        ds=[sum(a[j] for j in B[i]) for i in B]
        large+=int(max(ds)>4*min(ds))
        basegap=types(B,a)
        basegap.subtract(types(B,[1]*n))
        assert sign(basegap)>0
        for i in B:
            if a[i]==max(a):
                assert sign(diff(B,a,i))>0
                tests+=1
print("Exact checks:",graphs,"weighted graphs,",large,"with Delta>4delta,",
      tests,"maximum-bag deletions; each had strictly positive gain.")

# Is degree four sharp for the LOCAL claim? Construct a degree-five
# base: root 0 has children 1..5, each with four private leaves.
# Extend the first leaf by an eight-edge path, then double EVERY bag.
# This is 2-connected even though the base is a tree: deleting one
# vertex leaves each bag nonempty. The added tail makes radius >=4.
T=nx.Graph()
for j in range(5):
    T.add_edge(0,j+1)
    for k in range(4):
        T.add_edge(j+1,6+4*j+k)
nx.add_path(T,[6]+list(range(26,34)))
T=nx.convert_node_labels_to_integers(T,ordering="sorted")
a=[2]*len(T)
C=types(T,a)
rootgain=diff(T,a,0)
assert sign(rootgain)<0
G=nx.Graph()
for i,j in T.edges():
    G.add_edges_from(((i,x),(j,y)) for x in range(2) for y in range(2))
assert nx.is_biconnected(G)
ecc=Counter(nx.eccentricity(G).values())
r=min(ecc)
actual=lambda H: Counter(tuple(sorted((H.degree[u],H.degree[v]))) for u,v in H.edges())
assert actual(G)==C and r==nx.radius(T)>=4
G.remove_node((0,0))
audit=C.copy()
audit.subtract(actual(G))
assert audit==rootgain
assert any(sign(diff(T,a,i))>0 for i in T)
print("Degree-five limit, NOT a conjecture counterexample:",
      "edge types",sorted(C.items()),"eccentricities",sorted(ecc.items()),
      "R-r",sp.expand(exact(C)-r),"root-copy deletion gain",sp.expand(exact(rootgain)),
      "positive/zero/negative deletion signs among bags",
      sorted(Counter(sign(diff(T,a,i)) for i in T).items()))
```
