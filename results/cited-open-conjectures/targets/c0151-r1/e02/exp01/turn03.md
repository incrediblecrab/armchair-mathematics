```python
from itertools import combinations
from functools import lru_cache
from math import isqrt, lcm
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import networkx as nx

@lru_cache(None)
def h(a,b):
    return sum(1 if (i-j)%5 in (0,1,4) else -1
               for i in range(5) if a>>i&1 for j in range(5) if b>>j&1)

def graph(S):
    G=nx.cycle_graph(5)
    for i,a in enumerate(S,5):
        G.add_edges_from((i,j) for j in range(5) if abs(a)>>j&1)
    for (i,a),(j,b) in combinations(enumerate(S,5),2):
        f=h(abs(a),abs(a))*h(abs(b),abs(b))
        r=isqrt(f)
        assert r*r==f
        z=h(abs(a),abs(b))-(r if a*b>0 else -r)
        assert z in (0,2)
        if z: G.add_edge(i,j)
    return G

def certificates(G,v):
    # For G-v enumerate partitions with clique budgets (1,1,1) or (1,2).
    # F=9*(4*n^2/9-upper_bound_on_P) has contributions
    # 8*n*z-4*z^2-18*z*deg_w(v)+6*sum_{missing cross pairs} w_i*w_j,
    # where z=w_v. Every omitted edge is counted as an UNORDERED pair.
    V=tuple(i for i in G if i!=v)
    H=G.subgraph(V)
    def ind(A):
        return not any(H.has_edge(a,b) for a,b in combinations(A,2))
    def tf(A):
        return not any(H.has_edge(a,b) and H.has_edge(a,c) and H.has_edge(b,c)
                       for a,b,c in combinations(A,3))
    out={}
    for m in range(1,1<<len(V)):
        I=tuple(a for j,a in enumerate(V) if m>>j&1)
        if not ind(I): continue
        T=tuple(a for a in V if a not in I)
        if not tf(T): continue
        def put(parts):
            missing=tuple(sorted((min(a,b),max(a,b))
                         for A,B in combinations(parts,2) for a in A for b in B
                         if not G.has_edge(a,b)))
            out[missing]=parts
        put((I,T))
        for t in range(1,1<<len(T)):
            J=tuple(a for j,a in enumerate(T) if t>>j&1)
            K=tuple(a for a in T if a not in J)
            if K and ind(J) and ind(K): put((I,J,K))
    # Drop a certificate if another counts a superset of its missing edges.
    sets={f:frozenset(f) for f in out}
    return [(f,out[f]) for f in out if not any(sets[f]<s for s in sets.values())]

for S in [(-30,-29,-22,-11,1),(-26,-22,-21,-13,-11)]:
    G=graph(S); n=len(G)
    print("S",S,"edges",sorted(tuple(sorted(e)) for e in G.edges()))
    aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    orbits=sorted({tuple(sorted({f[v] for f in aut})) for v in G})
    print("automorphisms",len(aut),"vertex orbits",orbits)
    for orb in orbits:
        v=orb[0]; V=[i for i in G if i!=v]; cs=certificates(G,v)
        rows=[]
        for f,parts in cs:
            # Write w_i=z+u_i for i != v. Columns are coefficients of
            # z^2 and z*u_i; remaining u_i*u_j coefficients are nonnegative.
            rows.append([8*n-4-18*G.degree(v)+6*len(f)]+
                        [8-18*int(G.has_edge(i,v))+6*sum(i in e for e in f)
                         for i in V])
        R=np.array(rows,dtype=int)
        # Maximize the least coefficient in a convex combination. Floating
        # LP only SELECTS multipliers; verify certificates with integers.
        res=linprog([0]*len(cs)+[-1],A_ub=np.c_[-R.T,np.ones(len(V)+1)],
                    b_ub=np.zeros(len(V)+1),A_eq=[[1]*len(cs)+[0]],b_eq=[1],
                    bounds=[(0,None)]*len(cs)+[(None,None)],method='highs')
        assert res.success
        fr=[Fraction(float(x)).limit_denominator(100000) for x in res.x[:-1]]
        den=lcm(*(x.denominator for x in fr))
        mult=[int(x*den) for x in fr]
        coeff=[sum(m*r[j] for m,r in zip(mult,rows)) for j in range(n)]
        print("min-weight orbit",orb,"partitions",len(cs),"combined coefficients",
              coeff,"den",sum(mult),"CERTIFIED" if min(coeff)>=0 else "unresolved")
        if min(coeff)>=0:
            print("  partitions with integer multipliers",
                  [(m,parts) for m,(f,parts) in zip(mult,cs) if m])
        else:
            dual=[Fraction(float(-x)).limit_denominator(100000) for x in res.ineqlin.marginals]
            print("  obstruction to linear-coefficient test: [constant,vertices]",
                  ["constant"]+V,dual)
```
