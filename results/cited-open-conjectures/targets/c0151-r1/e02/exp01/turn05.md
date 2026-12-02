```python
from itertools import combinations, combinations_with_replacement
from fractions import Fraction
from collections import Counter
import networkx as nx
import numpy as np
import sympy as s
from scipy.optimize import linprog

# Seek one short, weight-independent certificate for BOTH residual templates.
# At a violating maximum on the normalized simplex, min(Aw) >= P > 4/9.
# Write 18Aw = 9*1 + F*c. Then l_i = 1+(Fc)_i >= 0 and
# T = w'Aw = 1/2 + c'Hc/324. An identity
# b-c'Hc = sum r_ij*l_i*l_j with r_ij >= 0 and b <= 30 suffices:
# four-colorability gives P <= 3T/4 <= 4/9.
examples = [
    ((-30,-29,-22,-11,1),
     [(0,1),(0,4),(0,6),(0,8),(0,9),(1,2),(1,5),(1,7),(1,8),
      (2,3),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,8),(4,5),
      (4,6),(4,7),(5,9),(6,9),(7,8),(7,9),(8,9)]),
    ((-26,-22,-21,-13,-11),
     [(0,1),(0,4),(0,7),(0,8),(0,9),(1,2),(1,5),(1,6),(1,9),
      (2,3),(2,6),(2,7),(2,8),(3,4),(3,5),(3,8),(3,9),(4,5),
      (4,6),(4,7),(5,7),(5,8),(6,8),(6,9),(7,9)])
]
x=s.symbols('x')
for S,edges in examples:
    G=nx.Graph()
    G.add_nodes_from(range(10))
    G.add_edges_from(edges)
    A=s.Matrix(nx.to_numpy_array(G,nodelist=range(10),dtype=int).tolist())
    one=s.ones(10,1)
    assert A*one==5*one
    assert max(map(len,nx.find_cliques(G)))==3
    D=s.eye(10)[:,:9]-s.eye(10)[:,9]*s.ones(1,9)
    idx=(A*D).rref()[1]
    B=D[:,list(idx)]; F=A*B; H=B.T*F; r=F.cols
    assert r==5
    p=s.Poly(A.charpoly(x).as_expr(),x).exquo(s.Poly(x**4,x))
    pos=[(a,b,k) for (a,b),k in p.intervals(eps=s.Rational(1,10**10)) if a>0]
    assert sum(k for a,b,k in pos)==3
    d0=sum(k*a*a for a,b,k in pos)-s.Rational(400,9)
    d1=sum(k*b*b for a,b,k in pos)-s.Rational(400,9)
    print("S",S,"unit-weight sextic",s.factor(p.as_expr()),
          "unit D lies in", (s.floor(1000*d0)/1000,s.ceiling(1000*d1)/1000))

    # Orbit sums make the rational polynomial identities shorter.
    aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    pairs=list(combinations_with_replacement(range(10),2))
    orbits=sorted({tuple(sorted({tuple(sorted((f[i],f[j]))) for f in aut}))
                   for i,j in pairs})
    mon=list(combinations_with_replacement(range(r),2))
    def coefficient(i,j):
        return [F[i,a]+F[j,a] for a in range(r)]+[
            F[i,a]*F[j,b]+(F[i,b]*F[j,a] if a!=b else 0) for a,b in mon]
    M=s.Matrix.hstack(*(sum((s.Matrix(coefficient(i,j)) for i,j in orb),
                            s.zeros(r+len(mon),1)) for orb in orbits))
    rhs=s.Matrix([0]*r+[-(1 if a==b else 2)*H[a,b] for a,b in mon])
    cost=[len(orb) for orb in orbits]
    res=linprog(cost,A_eq=np.array(M,dtype=float),b_eq=np.array(rhs,dtype=float).ravel(),
                bounds=(0,None),method="highs")
    if res.success:
        z=s.Matrix([s.Rational(Fraction(float(t)).limit_denominator(10**6)) for t in res.x])
        assert min(z)>=0 and M*z==rhs
        cap=sum(m*t for m,t in zip(cost,z))
        print("verified b",cap,"T upper",s.Rational(1,2)+cap/324,
              "P upper",s.Rational(3,8)+cap/432,
              "margin",s.Rational(4,9)-s.Rational(3,8)-cap/432)
        print("identity as (multiplier, orbit representative, orbit size):",
              [(t,o[0],len(o)) for o,t in zip(orbits,z) if t])
    else:
        print("LP found no identity:",res.message)

    # Independently certify the boundary: on deleting any cell there is an
    # independent set meeting every triangle. Also certify a full 4-coloring.
    def independent(U):
        return not any(G.has_edge(i,j) for i,j in combinations(U,2))
    tri=[set(t) for t in combinations(G,3) if all(G.has_edge(*e) for e in combinations(t,2))]
    certs=[]
    for v in G:
        U=tuple(i for i in G if i!=v)
        I=next((I for k in range(10) for I in combinations(U,k)
                if independent(I) and all(v in t or not t.isdisjoint(I) for t in tri)),None)
        assert I is not None
        certs.append(I)
    print("triangle transversals after deleting v=0,...,9:",certs)
    independent_sets=[set(t) for k in range(1,5) for t in combinations(G,k) if independent(t)]
    def color(U,left):
        if not U: return ()
        if not left: return None
        v=min(U)
        for t in independent_sets:
            if v in t and t<=U:
                tail=color(U-t,left-1)
                if tail is not None: return (tuple(sorted(t)),)+tail
    col=color(set(G),4)
    assert col is not None
    print("4-coloring",col)
```
