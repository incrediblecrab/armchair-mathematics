```python
from collections import Counter
from fractions import Fraction
from itertools import accumulate, combinations, product
from math import factorial, prod

import networkx as nx
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

def certify(label, vertices, S, K, project, generators, expected_volume):
    # Work in the quotient lattice specified by project. In each example S
    # spans a saturated unimodular simplex in the smaller coordinate lattice.
    rays = {v: project(v) for v in vertices}
    N = len(next(iter(rays.values())))
    assert all(not any(rays[v]) for v in S)
    assert all(len(F) == N and F.isdisjoint(S) for F in K)
    for g in generators:
        assert frozenset(map(g, S)) == S
        assert {frozenset(map(g, F)) for F in K} == K
    ridges = Counter(F - {v} for F in K for v in F)
    assert set(ridges.values()) == {2}

    cones, volumes = [], Counter()
    for F in K:
        A = DomainMatrix.from_list(list(map(list, zip(*(rays[v] for v in sorted(F))))), ZZ)
        volume = abs(int(A.det()))
        assert volume
        volumes[volume] += 1
        B, den = A.inv_den()
        den = int(den)
        sign = 1 if den > 0 else -1
        B = [[sign*int(x) for x in row] for row in B.to_list()]
        den = abs(den)
        # phi=1 at the lifted boundary rays, phi<=1 on all vertices:
        # each cone lies over a single supporting face of the quotient Q.
        normal = tuple(map(sum, zip(*B)))
        assert all(sum(a*b for a,b in zip(normal,r)) <= den for r in rays.values())
        cones.append((B, den, volume))
    assert sum(v*c for v,c in volumes.items()) == expected_volume

    # Exact simplicial-fan localization for the gauge phi of Q.
    # At w, its value on cone A is sum(A^-1 w); the integration weight
    # is 1/(abs(det A) * product(A^-1 w)). Lower moments must cancel.
    base = 2 + max(abs(b) for B,_,_ in cones for row in B for b in row)
    w = [base**j for j in range(N)]
    moments = [Fraction(0) for _ in range(N+1)]
    for B, den, vol in cones:
        u = [sum(a*b for a,b in zip(row,w)) for row in B]
        assert all(u)
        for j in range(N+1):
            moments[j] += Fraction(sum(u)**j * den**(N-j), vol*prod(u))
    assert not any(moments[:-1]) and moments[-1] > 0
    print(label, "N", N, "joined simplex volumes (small lattice)", dict(volumes),
          "gauge intersection D^N", str(moments[-1]), flush=True)

def triple(n, vol):
    V = [v for v in product((0,1), repeat=n) if sum(v)==n//2 and
         all(1 <= v[i]+v[(i+1)%n]+v[(i+2)%n] <= 2 for i in range(n))]
    a = tuple(i%2 for i in range(n))
    b = tuple(1-x for x in a)
    S = frozenset((a,b))
    step = tuple(y-x for x,y in zip(a,b))
    def project(v):
        return tuple(v[i]-a[i]-(v[0]-a[0])*step[i] for i in range(1,n-1))
    def strips(v):
        tri = [v[i]+v[(i+1)%n]+v[(i+2)%n] for i in range(n)]
        return tuple(v[i] if a[i]==0 else 1-v[i] for i in range(n)) + tuple(
            tri[i]-1 if a[i]==0 else 2-tri[i] for i in range(n))
    ell = {v: strips(v) for v in V}
    assert ell[a] == (0,)*(2*n) and ell[b] == (1,)*(2*n)
    # A lattice simplex in the standard alcove triangulation is a chain
    # of prefix-sum vectors in one unit box. Recover K by face restriction.
    pref = {v: tuple(accumulate(v)) for v in V}
    graph = nx.Graph()
    graph.add_nodes_from(V)
    for u,v in combinations(V,2):
        delta = [p-q for p,q in zip(pref[u],pref[v])]
        if max(delta)-min(delta) <= 1:
            graph.add_edge(u,v)
    pieces = set()
    for i,j in product(range(2*n), repeat=2):
        face = [v for v in V if ell[v][i]==0 and ell[v][j]==1]
        pieces.update(frozenset(C) for C in nx.find_cliques(graph.subgraph(face)))
    K = {F for F in pieces if len(F)==n-2}
    assert all(F in K or any(F < H for H in K) for F in pieces)
    certify(f"triple n={n}", V, S, K, project, [
        lambda v: v[1:]+v[:1], lambda v: v[::-1], lambda v: tuple(1-x for x in v)
    ], vol)

def thin(n, r, q):
    k = 2*r
    V = list(product(range(k), repeat=n))
    S = frozenset((j,)*n for j in range(k))
    def project(v):
        return tuple(int(v[i]==j)-int(v[0]==j) for i in range(1,n) for j in range(k-1))
    # Facets of K before triangulation: for each column choose a row
    # in which that column vanishes. Restrict the staircase chains there.
    K = set()
    for omitted in product(range(n), repeat=k):
        allowed = [tuple(j for j in range(k) if omitted[j]!=i) for i in range(n)]
        if not all(allowed):
            continue
        def chains(pos, prefix):
            prefix = prefix + [tuple(allowed[i][p] for i,p in enumerate(pos))]
            if all(p+1==len(allowed[i]) for i,p in enumerate(pos)):
                K.add(frozenset(prefix))
                return
            for i,p in enumerate(pos):
                if p+1<len(allowed[i]):
                    chains(pos[:i]+(p+1,)+pos[i+1:], prefix)
        chains((0,)*n, [])
    smallvol = factorial(n*(k-1))//factorial(k-1)**n
    certify(f"thin n,r,q={n,r,q}", V, S, K, project, [
        lambda v: v[1:]+v[:1], lambda v: (v[1],v[0])+v[2:],
        lambda v: tuple(k-1-j for j in v)
    ], smallvol)
    # Numerators of barycentric coordinates, denominator q.
    box = {(a,)*r+(q-a,)*r for a in range(1,q)}
    assert all(sum(x)==r*q for x in box)
    orbits = {min(x,x[::-1]) for x in box}
    assert len(orbits)==q//2
    print("  joined volume in row lattice", smallvol*q**n, "diagonal box height",
          r, "box orbit count", len(orbits), flush=True)

for n,vol in ((4,4),(6,36),(8,576)):
    triple(n,vol)
for pars in ((2,2,3),(2,3,5),(3,2,4)):
    thin(*pars)

# Nonregular boundary from paper Example 3.23, also after nonreflexive dilation.
e = [tuple(int(i==j) for j in range(4)) for i in range(4)] + [(-1,)*4]
f = [tuple(x+y for x,y in zip(e[i], e[(i+1)%5])) for i in range(5)]
coords = dict(enumerate(e+f+[(0,)*4]))
def rot(v):
    return 10 if v==10 else (v//5)*5+(v+1)%5
reps = [(0,6,2,7),(0,6,5,7),(0,6,2,9),(0,6,5,9),(0,2,7,9)]
K = set()
for F in reps:
    for _ in range(5):
        K.add(frozenset(F))
        F = tuple(map(rot,F))
for s in (1,2):
    certify(f"C5 nonregular control scale={s}", list(coords), frozenset((10,)), K,
            lambda v: tuple(s*x for x in coords[v]), [rot], 25*s**4)
```
