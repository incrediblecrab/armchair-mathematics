```python
from collections import Counter
from itertools import combinations, product
from math import gcd
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.named_groups import AlternatingGroup

def classical_generators(unitary):
    if unitary:
        q, n = 9, 3
        def add(a,b):
            return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
        def mul(a,b):
            return (a%3*b%3 - (a//3)*(b//3))%3 + 3*((a%3*(b//3)+(a//3)*(b%3))%3)
        def dual(v):
            return tuple(a%3 + 3*((-int(a//3))%3) for a in v)
        scalar = 3
    else:
        q, n = 3, 4
        def add(a,b): return (a+b)%3
        def mul(a,b): return a*b%3
        def dual(v): return tuple(-a%3 for a in v[2:]) + v[:2]
        scalar = 1
    def dot(v,w):
        t = 0
        for a,b in zip(v,w):
            t = add(t,mul(a,b))
        return t
    inv = {a:next(b for b in range(1,q) if mul(a,b)==1) for a in range(1,q)}
    points = [(0,)*i+(1,)+w for i in range(n) for w in product(range(q),repeat=n-i-1)]
    points = [v for v in points if dot(v,dual(v))==0]
    ids = {v:i for i,v in enumerate(points)}
    for v in points:
        perm = []
        for w in points:
            k = mul(scalar,dot(w,dual(v)))
            z = tuple(add(a,mul(k,b)) for a,b in zip(w,v))
            h = inv[next(a for a in z if a)]
            perm.append(ids[tuple(mul(h,a) for a in z)])
        yield Permutation(perm)

def inspect(name, generators, expected):
    gs, last = [], 1
    for g in generators:
        G = PermutationGroup(gs+[g])
        o = int(G.order())
        if o > last:
            gs.append(g)
            last = o
        if o == expected:
            break
    assert last == expected
    n = G.degree
    E = np.arange(n,dtype=np.uint8)[None,:]
    for L in reversed(G.basic_transversals):
        E = np.concatenate([np.array(t.array_form,dtype=np.uint8)[E] for t in L.values()])
    ids = {v.tobytes():i for i,v in enumerate(E)}
    assert len(ids)==len(E)==expected
    edges = np.empty((expected,len(gs)),dtype=np.int32)
    for j,g in enumerate(gs):
        p = np.array(g.array_form,dtype=np.uint8)
        edges[:,j] = [ids[y.tobytes()] for y in p[E[:,np.argsort(p)]]]
    mat = csr_matrix((np.ones(edges.size,dtype=bool),edges.ravel(),
                      np.arange(0,edges.size+1,len(gs))),shape=(expected,expected))
    _,lab = connected_components(mat,directed=True,connection="strong")
    sizes = np.bincount(lab)
    for a in np.flatnonzero(sizes<=512):
        C = E[lab==a]
        x = C[0]
        o = int(Permutation(x.tolist()).order())
        if o==3 or o%3:
            continue
        z = x[x[x]]
        cubes = np.take_along_axis(C,np.take_along_axis(C,C,axis=1),axis=1)
        F = C[np.all(cubes==z,axis=1)]
        assert np.array_equal(F[0],x)
        fids = {y.tobytes():i for i,y in enumerate(F)}
        H = E[np.all(E[:,z]==z[E],axis=1)]
        images = {tuple(fids[y.tobytes()] for y in h[F[:,np.argsort(h)]]) for h in H}
        assert len({p[0] for p in images})==len(F)
        assert len(H)*len(F)==expected//len(C)*len(F)**2 or expected*len(F)==len(C)*len(H)
        tab = [[fids[y[t[np.argsort(y)]].tobytes()] for y in F] for t in F]
        tetra = 0
        block_indices = Counter()
        for tail in combinations(range(1,len(F)),3):
            B = frozenset((0,)+tail)
            if any({tab[i][j] for j in B} != B for i in B):
                continue
            assert all({tab[i][j] for i in B}==B for j in B)
            tetra += 1
            translates = {frozenset(p[i] for i in B) for p in images}
            if all(U==B or U.isdisjoint(B) for U in translates):
                assert set.union(*(set(U) for U in translates))==set(range(len(F)))
                block_indices[len(translates)] += 1
        power_columns = []
        v = np.arange(n,dtype=np.uint8)
        for k in range(1,o):
            v = x[v]
            if k>1 and gcd(k,o)==1 and lab[ids[v.tobytes()]]==a:
                assert not np.array_equal(x,v) and np.array_equal(v[x[np.argsort(v)]],x)
                power_columns.append(k)
        print(name,"order",o,"class",len(C),"cube fiber",len(F),
              "centralizer image on fiber",len(images),"tetrahedra through c",tetra,
              "G-blocks through c by [C_G(c^3):M]",dict(block_indices),
              "distinct commuting power exponents",power_columns,flush=True)

inspect("A7",AlternatingGroup(7).generators,2520)
inspect("PSU3(3)",classical_generators(True),6048)
inspect("PSp4(3)",classical_generators(False),25920)
```
