```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, prod
import numpy as np
from sympy import Matrix

# Compute semisimple class tables and their actual Levi inclusions.
# A class block consists of ALL g whose semisimple part belongs to one
# given class. A parabolic meets the block iff it meets its semisimple
# class, in which case every element of the block fixes a coset:
# C_G(s) is connected, C_G(s) intersect P is a rational parabolic of
# C_G(s), and its conjugates contain every rational unipotent of C_G(s).
def sweep(name, cartan, twist, qs, group_order):
    A = np.array(cartan, dtype=np.int64)
    r = len(A)
    E = np.eye(r, dtype=np.int64)
    S = []
    for i in range(r):
        m = E.copy()
        m[i] -= A[i]
        S.append(m)
    F = E[:, twist]
    assert all(np.array_equal(F @ S[i], S[twist[i]] @ F) for i in range(r))

    W, length, lookup = [E], [0], {E.tobytes(): 0}
    right = []
    for k, w in enumerate(W):
        row = []
        for s in S:
            u = w @ s
            key = u.tobytes()
            if key not in lookup:
                lookup[key] = len(W)
                W.append(u)
                length.append(length[k]+1)
            row.append(lookup[key])
        right.append(row)
    left = [[lookup[(s @ w).tobytes()] for s in S] for w in W]
    Ffixed = [np.array_equal(w @ F, F @ w) for w in W]
    nodes = tuple(range(r))
    orbits = []
    remaining = set(nodes)
    while remaining:
        i = min(remaining)
        orb = []
        while i in remaining:
            remaining.remove(i)
            orb.append(i)
            i = twist[i]
        orbits.append(tuple(sorted(orb)))

    def subgroup(J):
        elements, used = [0], {0}
        for x in elements:
            for i in J:
                y = right[x][i]
                if y not in used:
                    used.add(y)
                    elements.append(y)
        return elements

    def torus_types(J, elements):
        rem = set(elements)
        ans = []
        while rem:
            w = min(rem)
            rem.remove(w)
            cc = [w]
            for u in cc:
                for i in J:
                    v = right[left[u][i]][twist[i]]
                    if v in rem:
                        rem.remove(v)
                        cc.append(v)
            ans.append((w, len(cc)))
        return ans

    systems = {}
    for J in [nodes]+[tuple(i for i in nodes if i not in o) for o in orbits]:
        el = subgroup(J)
        systems[J] = (el, np.array([W[k] for k in el]), torus_types(J, el))

    for q in qs:
        N = group_order(q)
        tori = {}
        def torus(w):
            if w not in tori:
                B = Matrix(q*(W[w] @ F)-E)
                m = abs(int(B.det()))
                cols = [tuple(int(z)%m for z in col) for col in B.adjugate().columnspace()]
                # Use all lattice generators, not a basis of a mod-m span.
                assert len(cols)==r
                zero = (0,)*r
                todo, seen = [zero], {zero}
                for x in todo:
                    for col in cols:
                        y = tuple((a+b)%m for a,b in zip(x,col))
                        if y not in seen:
                            seen.add(y)
                            todo.append(y)
                assert len(todo)==m
                coords = []
                for x in todo:
                    h = gcd(m,*x)
                    coords.append((m//h,tuple(v//h for v in x)))
                tori[w] = coords
            return tori[w]

        def canonicalizer(mats):
            cache = {}
            def key(t):
                if t not in cache:
                    d,x = t
                    assert d**r < 2**63
                    v = (mats @ np.array(x,dtype=np.int64)) % d
                    val = int((v @ np.array([d**i for i in range(r)],dtype=np.int64)).min())
                    cache[t] = (d,val)
                return cache[t]
            return key

        el, mats, types = systems[nodes]
        fullkey = canonicalizer(mats)
        mass = Counter()
        for w,cc in types:
            T = torus(w)
            count = Counter(fullkey(t) for t in T)
            # Counting pairs (s, rational maximal torus containing s)
            # counts each s |C_G(s)_unip| times, by Steinberg's formula.
            weight = Fraction(cc,len(el)*len(T))
            for k,v in count.items():
                mass[k] += v*weight
        assert sum(mass.values())==1 and len(mass)==q**r
        sizes = {k:int(p*N) for k,p in mass.items()}
        assert all(Fraction(sz,N)==mass[k] for k,sz in sizes.items())
        by_order = defaultdict(list)
        for (d,_),sz in sizes.items():
            by_order[d].append(sz)
        flag = sum(q**length[k] for k in el if Ffixed[k])

        for omitted in orbits:
            J = tuple(i for i in nodes if i not in omitted)
            sub, wm, localtypes = systems[J]
            localkey = canonicalizer(wm)
            fusion = {}
            for w,_ in localtypes:
                for t in torus(w):
                    k,h = fullkey(t),localkey(t)
                    assert k in mass and fusion.setdefault(h,k)==k
            hits = set(fusion.values())
            hc = Counter(d for d,_ in fusion)
            # Same class-count sieve, now on blocks indexed by the order
            # of the semisimple part. Fusion resolves any sieve survivors.
            L = sum(sum(sorted(v)[:max(0,len(v)-hc[d])]) for d,v in by_order.items())
            D = sum(sz for k,sz in sizes.items() if k not in hits)
            levi_flag = sum(q**length[k] for k in sub if Ffixed[k])
            degree, rem = divmod(flag,levi_flag)
            assert rem==0 and N%degree==0 and L<=D
            if name=="A2" and q==2:
                assert (degree,D)==(7,48)
            print(name,q,"omit",omitted,"degree",degree,"semisimple classes G/L",
                  len(mass),len(fusion),"sieve",Fraction(L,N),"D",D,
                  "delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
            if 325*D<89*N:
                print("STRICT HIT: missed blocks (order, least Weyl-orbit coordinate code, size)",
                      sorted((d,c,sz) for (d,c),sz in sizes.items() if (d,c) not in hits),
                      "|G|",N,flush=True)

sweep("A2", [[2,-1],[-1,2]], (0,1), [2],
      lambda q:q**3*(q**3-1)*(q**2-1))
sweep("G2", [[2,-1],[-3,2]], (0,1), [3,4,5,7,8,9],
      lambda q:q**6*(q**6-1)*(q**2-1))
sweep("3D4", [[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]],
      (2,1,3,0), [2,3,4],
      lambda q:q**12*(q**8+q**4+1)*(q**6-1)*(q**2-1))
sweep("F4", [[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]],
      (0,1,2,3), [2,3,4],
      lambda q:q**24*prod(q**i-1 for i in (2,6,8,12)))
```
