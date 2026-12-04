```python
from math import isqrt, ceil, sqrt
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Switch to the three-tip template. A copy always has its mandatory edge
# to an original. Deleting a copy of degree <=4 cannot increase R: at
# each surviving neighbor of old degree h, the rise on surviving edges
# attributable to this endpoint is at most
# (h-1)(1/sqrt(h-1)-1/sqrt(h)) < 1/(2*sqrt(h)).
# This also works when adjacent neighbors both change, by telescoping
# the endpoint changes and using 1/sqrt(other surviving degree) <= 1.
# Hence a minimal violation has no copies of degree below 5.

for a in (1,2,3,7,16):
    H = nx.cycle_graph(6*a)
    tips = []
    for i in (0,2*a,4*a):
        v = i
        for _ in range(a):
            w = len(H)
            H.add_edge(v,w)
            v = w
        tips.append(v)
    L = list(zip(*[[nx.shortest_path_length(H,i,t) for i in H] for t in tips]))
    assert all(max(l)>=3*a for l in L) and nx.eccentricity(H,0)==3*a
    assert all(H.has_edge(i,j)==(max(abs(x-y) for x,y in zip(L[i],L[j]))<=1)
               for i in H for j in range(i))
    T = H.copy()
    T.remove_edge(3*a-1,3*a)
    print("a",a,"original degrees (tree, full)",
          [sorted(Counter(dict(g.degree()).values()).items()) for g in (T,H)])

# Rigorous lower bound on every degree-constrained optimization in the
# template, without imposing any bag-size bound. For each degree d and
# ordered pair of endpoint colors (original=0, copy=1), assign a price
# p(A,B,d) to the A-end of its edge to B. The two prices must sum to at
# most the edge's R cost. Sum these prices at vertices: require >= b_t
# at an original with t original neighbors, and >=0 at every copy.
# Distance-label compatibility ensures copies have <=4 original neighbors.
# The original-induced graph is the mandatory tree or the full skeleton.
# For a>=2 their degree counts are (5,9a-8,3) and (3,9a-6,3).
def optimize(D):
    n = 4*D+4
    def p(A,B,d): return (2*A+B)*D+d-1
    def b(t): return 4*D+t-1
    gap = n-1
    I,J,V,rhs = [],[],[],[]
    def row(terms,val):
        for j,c in terms:
            I.append(len(rhs)); J.append(j); V.append(c)
        rhs.append(val)
    S = 1<<34
    for A,B in ((0,0),(0,1),(1,1)):
        for d in range(5 if A else 1,D+1):
            for e in range(max(d if A==B else 1,5 if B else 1),D+1):
                row(((p(A,B,d),1),(p(B,A,e),1)),
                    isqrt(S*S//(d*e))/S-2e-7)
    for t in (1,2,3):
        for d in range(t,D+1):
            row(((b(t),1),(p(0,0,d),-t),(p(0,1,d),t-d)),0)
    for d in range(5,D+1):
        for t in (1,2,3,4):
            row(((p(1,0,d),-t),(p(1,1,d),t-d)),0)
    # Optimize the lesser of the per-original margins at a=2 and as a
    # grows, considering both possible original-induced graphs.
    for N,target in [((5,10,3),6),((3,12,3),6),((0,9,0),3)]:
        row([(b(t),-N[t-1]) for t in (1,2,3)]+[(gap,sum(N))],-target)
    C = coo_matrix((V,(I,J)),shape=(len(rhs),n)).tocsr()
    obj=np.zeros(n); obj[gap]=-1
    sol=linprog(obj,A_ub=C,b_ub=rhs,bounds=(-5,5),method="highs")
    assert sol.success,sol.message

    # Discard the solver's objective. Round just its endpoint prices,
    # then certify edge feasibility, copy nonnegativity and all three
    # claimed margins independently by integer arithmetic.
    P = [ceil(x*S)+128 for x in sol.x[:4*D]]
    for A,B in ((0,0),(0,1),(1,1)):
        for d in range(5 if A else 1,D+1):
            for e in range(5 if B else 1,D+1):
                assert P[p(A,B,d)]+P[p(B,A,e)] <= isqrt(S*S//(d*e))
    assert min(t*P[p(1,0,d)]+(d-t)*P[p(1,1,d)]
               for d in range(5,D+1) for t in (1,2,3,4))>=0
    bs = [min(t*P[p(0,0,d)]+(d-t)*P[p(0,1,d)] for d in range(t,D+1))
          for t in (1,2,3)]
    margins = [sum(x*y for x,y in zip(N,bs))-target*S
               for N,target in [((5,10,3),6),((3,12,3),6),((0,9,0),3)]]
    print("D",D,"prices b numerators",bs,
          "gap numerators [a=2 tree, a=2 full, increment per a]",margins,
          "denominator",S,flush=True)
    return min(margins)>=0

lo,hi=4,None
for D in (7,11,16,24,32,48,64,96,128):
    if not optimize(D):
        hi=D
        break
    lo=D
if hi:
    while hi-lo>1:
        m=(lo+hi)//2
        if optimize(m): lo=m
        else: hi=m
print("largest certified tested maximum degree",lo,
      "first noncertifying degree",hi)
```
