```python
from itertools import combinations
from math import comb
import networkx as nx

def f(k,d):
    return (5*d+1)//6 if k==5 else d-d//10

def haspath(A,k):
    def extend(v,used,left):
        if not left: return True
        return any(extend(w,used|{w},left-1) for w in A[v] if w not in used)
    return any(extend(v,{v},k-1) for v in A)

# Small tree components that might invalidate applying a path-saturation
# bound to fewer than a_k vertices. Test every missing edge of each tree.
for k,limit in [(5,5),(6,10)]:
    result=[]
    for z in range(1,limit):
        trees=[nx.empty_graph(1)] if z==1 else nx.nonisomorphic_trees(z)
        tot=sat=0
        for T in trees:
            tot+=1
            if haspath(T,k): continue
            for u,v in list(nx.non_edges(T)):
                T.add_edge(u,v)
                hit=haspath(T,k)
                T.remove_edge(u,v)
                if not hit: break
            else: sat+=1
        result.append((z,tot,sat))
    print("k, (order,trees,P_k-saturated trees)",k,result)

# With at least two blocks all pairs of masks (even a mask with
# itself) intersect in an s-clique, by the cross-block nonedges.
# If every mask has size >=s+1 then the spoke surplus D is >=b.
# For k=5 enumerate sharp core-complement size bounds for each d.
# In a complement star forest with r nontrivial stars there is an
# s-clique only if r<=d. A missing edge in an h-leaf star has common
# core clique number s+d-h-r. The block forest contributes at most 2
# vertices to a clique, so h<=d+2-r.
print("k=5: d, largest possible budget for q*D (equality allowed)")
for d in range(15):
    print(d,max(r*(d+2-r) for r in range(d+1))-comb(d,2)+f(5,d))
# For all larger d the upper envelope is (d+2)^2/4-C(d,2)+f_5(d).
# Increasing d by 6 changes this envelope by the following affine function.
import sympy as sp
z=sp.symbols("z")
P=(z+2)**2/4-z*(z-1)/2
print("6-step envelope difference",sp.expand(P.subs(z,z+6)-P+5))

# For k=6 arbitrary core, choose one of its s-cliques S. In the
# d-vertex remainder X let a_x be the number of missing edges to S.
# If a_x>0, the missing-edge test forces core degree >=s-2, whence
# a_x<=2+deg_X(x). Thus sum(a_x)-e(X)<=2d+e(X).
print("k=6: d, upper budget for q*D, lower q*D if all masks >s")
for d in range(5):
    print(d,2*d+comb(d,2)+f(6,d),20)

# When some mask has size s all masks contain that very same clique S.
# Vertices adjacent to all of S cannot have any spokes: a spoke in two
# identical blocks makes a long path in the common neighborhood of S.
# If x misses S, the size-s mask forces x to miss at most one vertex of
# S, and forces a spoke. If x is the only such vertex in its component
# of X, its spoke positions must dominate the block: other X-neighbors
# of x have no spokes. Compute the exact domination cost and shortest
# forbidden path obtainable from repeating a single good-vertex spoke.
for k,E in [(5,[(0,1),(0,2),(0,3),(1,4),(1,5)]),
            (6,[(0,j) for j in (1,2,3)]+[(j,4+2*(j-1)+i)
                                          for j in (1,2,3) for i in (0,1)])]:
    T=nx.Graph(E)
    dist=dict(nx.all_pairs_shortest_path_length(T))
    dom=next(h for h in range(1,len(T)+1)
             if any(all(any(dist[i][j]<=1 for j in C) for i in T)
                    for C in combinations(T,h)))
    print("k, domination number, min over spoke positions of longest through-spoke path order",
          k,dom,min(3+2*max(dist[i].values()) for i in T))

# Exact positive saturation controls. In K_s join F a center can be
# moved onto the universal S by swapping labels. Thus run the path
# test on the residual forest itself, including every single addition.
for k,E in [(5,[(0,1),(0,2),(0,3),(1,4),(1,5)]),
            (6,[(0,j) for j in (1,2,3)]+[(j,4+2*(j-1)+h)
                                          for j in (1,2,3) for h in (0,1)])]:
    T=nx.Graph(E)
    for q in (1,2,3):
        F=nx.disjoint_union_all([T]*q)
        assert not haspath(F,k)
        ok=0
        for x,y in list(nx.non_edges(F)):
            F.add_edge(x,y); ok+=haspath(F,k); F.remove_edge(x,y)
        s=4; m=len(F)
        print("control k,q,n,core/spokes/tree,RHS,successful/total nonedges",
              k,q,s+m,(comb(s,2),s*m,F.number_of_edges()),
              comb(s,2)+s*m+f(k,m),(ok,comb(m,2)-F.number_of_edges()))
```
