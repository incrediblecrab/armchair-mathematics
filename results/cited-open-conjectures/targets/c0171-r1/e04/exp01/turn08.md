```python
from collections import Counter
from functools import lru_cache
from math import isqrt
from random import Random
import networkx as nx
import sympy as sp

# A maximum independent bag of M>=2 false twins in a complete blow-up
# of a base of maximum degree four. Test deletion of ONE copy.
# D is its degree, a_j is neighboring bag size and d_j its expanded degree.
# M<=d_j<=4M. Among a neighbor's d_j-1 surviving neighbors, M-1 have
# degree D; all others have degree >=a_j.
M,p,c,alpha = sp.symbols("M p c alpha", real=True)
def identity(lhs,rhs):
    assert sp.cancel(lhs-rhs)==0

identity(7*(M-1)-(4*M-1),3*(M-2))  # alpha_j=(M-1)/(d_j-1)>=1/7
# p_j=sqrt(a_j/D), c_j=sqrt(4M/d_j). Then sum p_j^2=1, 1<=c_j<=2.
# AM-GM on surviving edges, charging each affected endpoint half the
# increase in its squared rescaling factor, gives the following local
# lower bound in units of c_j sqrt(D)/sqrt(4M). Its slope in alpha is >=0.
term=p*p-(alpha*p*p+(1-alpha)*p)/2
identity(sp.diff(term,alpha),p*(1-p)/2)
identity(14*term.subs(alpha,sp.Rational(1,7)),13*p*p-6*p)
lam=sp.Rational(2,3)
identity(c*(13*p*p-6*p)-13*lam*p*p+9*c*c/(13*(c-lam)),
         13*(c-lam)*(p-3*c/(13*(c-lam)))**2)
identity(c*c-3*(c-lam),(c-2)*(c-1))
# Thus c^2/(c-lambda)<=3. Summing at most four terms proves strict gain.
identity((13*lam-4*sp.Rational(27,13))/14,sp.Rational(1,39))
print("Maximum-bag singleton gain >= sqrt(D)/(39 sqrt(4M)) > 0.",flush=True)

def types(B,a):
    d={i:sum(a[j] for j in B[i]) for i in B}
    C=Counter()
    for i,j in B.edges():
        C[tuple(sorted((d[i],d[j])))]+=a[i]*a[j]
    return C

def change(C,B,a,i):
    b=a.copy()
    b[i]-=1
    dif=C.copy()
    dif.subtract(types(B,b))
    return dif

def exact(C):
    return sum(k/sp.sqrt(x*y) for (x,y),k in C.items())

P=1<<100
@lru_cache(None)
def unit(q):
    return isqrt(P*P//q)

def sign(C):
    z=sum(k*unit(x*y) for (x,y),k in C.items())
    lo=z+sum(min(k,0) for k in C.values())
    hi=z+sum(max(k,0) for k in C.values())
    if lo>0 or hi<0:
        return 1 if lo>0 else -1
    return int(sp.sign(sp.simplify(exact(C))))

edges=[(0,5),(0,7),(0,9),(1,3),(1,4),(1,6),(1,8),(2,4),(2,7),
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
        a=[rng.choice((1,1,1,2,3,7,31,255)) for i in range(n)]
        if max(a)==1:
            continue
        graphs+=1
        ds=[sum(a[j] for j in B[i]) for i in B]
        large+=int(max(ds)>4*min(ds))
        C=types(B,a)
        dif=C.copy()
        dif.subtract(types(B,[1]*n))
        assert sign(dif)>0
        for i in B:
            if a[i]==max(a):
                assert sign(change(C,B,a,i))>0
                tests+=1
print("Exact checks:",graphs,"weighted graphs;",large,"with Delta>4delta;",
      tests,"maximum-bag deletions, all strictly positive.",flush=True)

# Degree-five sharpness test: a root with five children, each with four
# private leaves. Extend leaf 6 by eight edges, then double every bag.
T=nx.Graph()
for j in range(5):
    T.add_edge(0,j+1)
    for k in range(4):
        T.add_edge(j+1,6+4*j+k)
nx.add_path(T,[6]+list(range(26,34)))
a=[2]*len(T)
C=types(T,a)
rootgain=change(C,T,a,0)
G=nx.Graph()
for i,j in T.edges():
    G.add_edges_from(((i,x),(j,y)) for x in range(2) for y in range(2))
assert nx.is_biconnected(G)
actual=lambda H: Counter(tuple(sorted((H.degree[u],H.degree[v]))) for u,v in H.edges())
assert actual(G)==C
ecc=Counter(nx.eccentricity(G).values())
r=min(ecc)
assert r==nx.radius(T)>=4
G.remove_node((0,0))
audit=C.copy()
audit.subtract(actual(G))
assert audit==rootgain and sign(rootgain)<0 and nx.radius(G)==r
signs=Counter(sign(change(C,T,a,i)) for i in T)
assert signs[1]>0
print("Doubled degree-five base: edge types",sorted(C.items()),
      "eccentricities",sorted(ecc.items()),"R-r",sp.expand(exact(C)-r),
      "root-copy deletion gain",sp.expand(exact(rootgain)),
      "bag deletion sign counts",sorted(signs.items()))
```
