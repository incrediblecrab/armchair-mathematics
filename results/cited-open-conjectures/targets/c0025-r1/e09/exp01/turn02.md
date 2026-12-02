```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from math import gcd
import numpy as np
import sympy as sp

def experiment(name, C, twist, relative_nodes, degrees):
    C = np.array(C, dtype=np.int16)
    r = len(C)
    I = np.eye(r, dtype=np.int16)
    S = [I - np.outer(I[i], C[i]) for i in range(r)]
    sigma = I[:, twist]
    W, idx = [I], {I.tobytes(): 0}
    for w in W:
        for s in S:
            v = w @ s
            key = v.tobytes()
            if key not in idx:
                idx[key] = len(W)
                W.append(v)
    W = np.stack(W)
    assert len(W) == {4:1152, 6:51840}[r]
    conj = np.array([[idx[v.tobytes()] for v in s @ W @ S[twist[i]]]
                     for i,s in enumerate(S)], dtype=np.int32)

    def torus_points(w):
        # Coordinates in the simple coroot basis, for the simply connected cover.
        B = sp.Matrix((2 * W[w] @ sigma - I).tolist())
        d = abs(int(B.det()))
        adj = B.adjugate()
        gen = [tuple(int(x) % d for x in adj.col(i)) for i in range(r)]
        pts = [(0,) * r]
        seen = set(pts)
        for a in pts:
            for h in gen:
                b = tuple((x+y) % d for x,y in zip(a,h))
                if b not in seen:
                    seen.add(b)
                    pts.append(b)
        assert len(pts) == d
        out = []
        for a in pts:
            k = reduce(gcd, a, d)
            out.append((d//k, tuple(x//k for x in a)))
        return out

    point_cache = {}
    nodes = set(range(r))
    all_terms = []
    all_points = defaultdict(set)
    for J in [nodes] + [nodes - set(O) for O in relative_nodes]:
        assert {twist[i] for i in J} == J
        H, seen = [0], {0}
        for j in H:
            for i in J:
                k = idx[(W[j] @ S[i]).tobytes()]
                if k not in seen:
                    seen.add(k)
                    H.append(k)
        roots = np.unique(np.concatenate([C[i] @ W[H] for i in J]), axis=0)
        terms = []
        while seen:
            w = min(seen)
            orb = [w]
            seen.remove(w)
            for x in orb:
                for i in J:
                    y = int(conj[i,x])
                    if y in seen:
                        seen.remove(y)
                        orb.append(y)
            if w not in point_cache:
                point_cache[w] = torus_points(w)
            pts = point_cache[w]
            weight = Q(len(orb), len(H)*len(pts))
            for d, a in pts:
                # N is the number of positive roots in the semisimple centralizer.
                zeros = int(np.count_nonzero((roots @ np.array(a)) % d == 0))
                assert zeros % 2 == 0
                terms.append((d, a, zeros//2, weight))
                all_points[d].add(a)
        assert sum(t[-1] for t in terms) == 1
        all_terms.append(terms)

    # Rational semisimple classes are precisely the stable geometric Weyl
    # orbits here: semisimple centralizers in the simply connected group are connected.
    lookup = {}
    for d, pts in all_points.items():
        assert d**r <= 2**63-1
        powers = np.array([d**i for i in range(r)], dtype=np.int64)
        remaining = {int(np.array(a) @ powers): a for a in pts}
        while remaining:
            a = remaining[min(remaining)]
            codes = np.unique(((W @ np.array(a)) % d) @ powers)
            tag = (d, int(codes[0]))
            for k in remaining.keys() & set(map(int, codes)):
                lookup[d, remaining.pop(k)] = tag

    mass, N = Counter(), {}
    for d, a, n, wt in all_terms[0]:
        c = lookup[d,a]
        assert N.setdefault(c,n) == n
        mass[c] += wt
    assert len(mass) == 2**r and sum(mass.values()) == 1
    cen = {c: 2**(2*N[c])/m for c,m in mass.items()}
    assert all(v.denominator == 1 for v in cen.values())
    ident = (1,0)
    print(name, "simply connected order", cen[ident], "semisimple classes", len(mass))
    for j, terms in enumerate(all_terms[1:]):
        pi = Counter()
        for d, a, nL, wt in terms:
            c = lookup[d,a]
            # Each fused Levi class contributes |C_G|/(|C_L| |C_U|).
            # Its torus weight summed in L is 2^(2*nL)/|C_L|.
            pi[c] += wt * 2**(N[c]-nL) / mass[c]
        assert all(v.denominator == 1 for v in pi.values())
        assert pi[ident] == degrees[j]
        zeros = sorted(c for c in mass if not pi[c])
        delta = sum(mass[c] for c in zeros)
        by_order = Counter()
        for c in zeros:
            by_order[c[0]] += mass[c]
        print("omit", j+1, "pi(1)", pi[ident], "zero semisimple strata", len(zeros),
              "delta", delta, "margin", delta-Q(89,325))
        print("  missed Jordan-stratum mass by order of semisimple part:",
              " ".join(f"{d}:{v}" for d,v in sorted(by_order.items())))
        if delta < Q(89,325):
            print("  zero strata ((order,packed orbit minimum), centralizer, positive roots):",
                  [(c,int(cen[c]),N[c]) for c in zeros])

experiment("F4(2)",
           [[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]],
           [0,1,2,3], [(0,),(1,),(2,),(3,)], [69615,3132675,3132675,69615])
C6 = 2*np.eye(6, dtype=np.int16)
for a,b in [(1,3),(3,4),(2,4),(4,5),(5,6)]:
    C6[a-1,b-1] = C6[b-1,a-1] = -1
experiment("2E6(2)", C6, [5,1,4,3,2,0], [(1,),(3,),(2,4),(0,5)],
           [3968055,1178512335,3535537005,23108085])
```
