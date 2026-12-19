```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for tail in partitions(n - i, i):
            yield (i,) + tail

def unip_order(p):
    u = 1
    while u < max(p, default=0):
        u *= 3
    return u

def sp(n):
    assert n % 2 == 0
    k = n // 2
    return 3**(k*k) * prod(3**(2*i)-1 for i in range(1, k+1))

def orth(n, disc):
    if not n:
        return 1
    k = n // 2
    if n % 2:
        return 2 * sp(2*k)
    return (2 * 3**(k*(k-1)) * (3**k - (-1)**k * disc)
            * prod(3**(2*i)-1 for i in range(1, k)))

def fixed_lines(rank, disc, radical, s):
    if not rank:
        return 0
    k = rank // 2
    if rank % 2:
        vectors = 3**(2*k) + (-1)**k * disc * s * 3**k
    else:
        vectors = 3**(2*k-1) - (-1)**k * disc * 3**(k-1)
    return 3**radical * vectors // 2

def signed_unipotents(n):
    for p in partitions(n):
        a = Counter(p)
        if any(i % 2 == 0 and h % 2 for i, h in a.items()):
            continue
        odds = [i for i in a if i % 2]
        colsq = sum(min(i,j) for i in p for j in p)
        dim_c = (colsq - sum(a[i] for i in odds)) // 2
        dim_levi = sum(h * (h - 1 if i % 2 else h + 1) // 2
                       for i, h in a.items())
        for signs in product((1,-1), repeat=len(odds)):
            mid = dict(zip(odds, signs))
            disc, c = 1, 3**(dim_c-dim_levi)
            for i, h in a.items():
                # Remove the hyperbolic pairs; retain the middle form for odd i.
                disc *= (-1)**((i//2)*h) * mid.get(i, 1)
                c *= orth(h, mid[i]) if i % 2 else sp(h)
            fixed = tuple(fixed_lines(a[1], mid.get(1,1), len(p)-a[1], s)
                          for s in (1,-1))
            yield disc, c, unip_order(p), fixed

def residual_classes(maxdim):
    # Records: dimension, quadratic discriminant, spinor norm, centralizer, order.
    records = [(0,1,1,1,1)]
    for d in range(1, maxdim//2 + 1):
        t = 3**d
        for e in (1,-1):  # GL reciprocal pair / unitary self-reciprocal
            M = t-e
            seen = set()
            for j in range(1, M):
                if j in seen or 2*j % M == 0:
                    continue
                orb, x = set(), j
                while x not in orb:
                    orb.add(x)
                    x = 3*x % M
                seen |= orb | {-y % M for y in orb}
                if len(orb) != (d if e == 1 else 2*d):
                    continue
                if ((-j % M) in orb) != (e == -1):
                    continue
                local = []
                for b in range(1, maxdim//(2*d) + 1):
                    for p in partitions(b):
                        a = Counter(p)
                        colsq = sum(min(i,k) for i in p for k in p)
                        c = t**(colsq - sum(h*h for h in a.values()))
                        for h in a.values():
                            c *= t**(h*(h-1)//2) * prod(t**k-e**k for k in range(1,h+1))
                        local.append((2*d*b, (-1)**(d*b)*e**b, (-1)**(j*b),
                                      c, (M//gcd(j,M))*unip_order(p)))
                records += [(v+w, D*E, S*T, C*K, lcm(o,u))
                            for v,D,S,C,o in records for w,E,T,K,u in local
                            if v+w <= maxdim]
    return records

def run(m):
    n, disc = 2*m+1, (-1)**m
    O = orth(n, disc)
    G = O//4
    prim = [list(signed_unipotents(i)) for i in range(n+1)]
    masses, der, means = Counter(), [0,0], [0,0]
    by_order = defaultdict(lambda: [0,0])
    degrees = [3**m * (3**m+s)//2 for s in (1,-1)]

    for w,E,T,K,u in residual_classes(n):
        for b in range(n-w+1):  # dimension of the -1 primary component
            a = n-w-b
            for D,C,h,F in prim[a]:
                for B,L,k,H in prim[b]:
                    if D*B*E != disc:
                        continue
                    det, spin = (-1)**b, B*T
                    centralizer = C*L*K
                    assert O % centralizer == 0
                    size = O//centralizer
                    masses[det,spin] += size
                    if (det,spin) != (1,1):
                        continue
                    order = lcm(h, k*(2 if b else 1), u)
                    fixed = [x+y for x,y in zip(F,H)]
                    if order == 1:
                        assert fixed == degrees and size == 1
                    for i,f in enumerate(fixed):
                        means[i] += size*f
                        if f == 0:
                            der[i] += size
                            by_order[order][i] += size

    assert len(masses) == 4 and set(masses.values()) == {G}
    assert means == [G,G]
    print("m =", m, "|Omega| =", G)
    for i,s in enumerate((1,-1)):
        delta = Fraction(der[i],G)
        print("norm",s,"degree",degrees[i],"derangements",der[i],
              "delta",delta,"excess",delta-Fraction(89,325))
    if m == 4:
        subtotal = [Fraction(x,G) for x in by_order[41]]
        print("order 41 only:", *(str(x) for x in subtotal))
        assert subtotal == [Fraction(5,41),0]

for m in (3,4):
    run(m)
```
