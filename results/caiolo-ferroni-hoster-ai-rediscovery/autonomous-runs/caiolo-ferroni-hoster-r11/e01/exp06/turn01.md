```python
from functools import cache
from itertools import product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

def gamma(ranks, deleted):
    R, *u = ring(",".join("uvw"[:len(ranks)]), ZZ)
    q = [v + 2 for v in u]
    zero, one = R.zero, R.one

    @cache
    def gaussian(i, b, a):
        if a == 0 or a == b:
            return one
        return gaussian(i, b-1, a-1) + q[i]**a * gaussian(i, b-1, a)

    @cache
    def component(i, b, a, jump):
        return gaussian(i, b, a) * q[i]**(a*jump)

    types = sorted((sum(a)+e, a, e)
                   for a in product(*(range(r) for r in ranks))
                   for e in (0, 1)
                   if not (deleted and e and not any(a)))
    # F is the bottom row of K^{-1}: solve F K = (1,0,...,0).
    F = [[one]]
    for h, b, E in types[1:]:
        A = [zero]*(h+1)
        C = [zero]*(h+1)
        top = h == types[-1][0]
        for (k, a, e), P in zip(types, F):
            if e > E or any(s > t for s, t in zip(a, b)):
                continue
            d = h-k
            assert d > 0
            z = (-1)**d * one
            for i in range(len(ranks)):
                z = z * component(i, b[i], a[i], E-e)
            for j, p in enumerate(P):
                v = z*p
                for l in range(d+1):
                    A[j+l] = A[j+l] - v
                if top:
                    C[j+d] = C[j+d] + v
        F.append(A)
        if top:
            H = [s+t for s, t in zip(A, C)]  # (F B)_top, including B_top,top
    assert H.pop() == zero and H == H[::-1]
    n = len(H)-1
    G = []
    for j in range(n//2+1):
        p = H[j]
        G.append(p)
        for k in range(n-2*j+1):
            H[j+k] = H[j+k] - comb(n-2*j, k)*p
    assert not any(H)
    return G, len(types)

def disc(g):
    if len(g) == 3:
        c,b,a = g
        return b*b - 4*a*c
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def evaluate(p, orders):
    v = [q-2 for q in orders]
    total = 0
    for m,c in p.items():
        term = int(c)
        for t,k in zip(v,m):
            term *= t**k
        total += term
    return total

for ranks in [(3,4), (4,4), (3,3,3)]:
    for deleted in (False, True):
        G, size = gamma(ranks, deleted)
        D = disc(G)
        coeff = list(map(int, D.values()))
        print("ranks", ranks, "deleted", deleted, "types", size, flush=True)
        print("shifted gamma minimum supported coefficients:",
              [min(map(int, p.values())) for p in G])
        print("shifted discriminant: multidegree, support, negative count, minimum supported coefficient, constant:",
              tuple(max(m[i] for m in D) for i in range(len(ranks))),
              len(D), sum(c < 0 for c in coeff), min(coeff),
              evaluate(D, (2,)*len(ranks)))
        examples = ([(2,2), (2,8), (8,2)] if len(ranks)==2 else
                    [(2,2,2), (2,2,4), (2,4,16), (2,8,64)])
        for qs in examples:
            g = [evaluate(p, qs) for p in G]
            print("orders", qs, "gamma", g, "discriminant", disc(g), flush=True)
        if min(coeff) < 0:
            orders = (2,3,4,5,7,8,9,16,27,64,256,65536)
            for qs in product(orders, repeat=len(ranks)):
                g = [evaluate(p, qs) for p in G]
                if disc(g) < 0:
                    print("COUNTEREXAMPLE:", ranks, deleted, qs, g, disc(g), flush=True)
                    break
            else:
                print("no negative discriminant on grid", orders, flush=True)
```
