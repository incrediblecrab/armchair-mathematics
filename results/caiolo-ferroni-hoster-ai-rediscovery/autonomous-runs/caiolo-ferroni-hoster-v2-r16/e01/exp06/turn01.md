```python
from functools import cache
from itertools import product, combinations_with_replacement
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

def experiment(dims):
    m = len(dims)
    R, *v = ring(",".join("abc"[:m]), ZZ)
    q = [2 + t for t in v]
    zero, one = R.zero, R.one
    origin = (0,) * m

    @cache
    def gaussian(i, n, k):
        if not 0 <= k <= n:
            return zero
        if k == 0 or k == n:
            return one
        return gaussian(i, n-1, k-1) + q[i]**k * gaussian(i, n-1, k)

    types = sorted((sum(u)-(m-1)*e, e, u)
                   for e in (0, 1)
                   for u in product(*(range(e, d+e) for d in dims))
                   if not (e and max(u) == 1))
    rank = types[-1][0]
    assert (len(types), rank) == {(3,4):(23,6), (3,3,3):(53,7)}[dims]

    # B=ζ^sgn, A=(ζ^rev)^sgn. The dual kernel is A^{-1}B,
    # hence H*=F A where F=((B-x A)/(1-x))^{-1}.
    # Compute the bottom row of F by triangular convolution.
    F = [[one]]
    for it, (rt, delta, w) in enumerate(types[1:], 1):
        f = [zero for _ in range(rt+1)]
        h = [zero for _ in range(rt+1)]
        for js, (rs, eps, u) in enumerate(types[:it]):
            d = rt-rs
            if not d or eps > delta:
                continue
            z = one
            for i in range(m):
                n, k = w[i]-delta, u[i]-eps
                if k > n:
                    z = zero
                    break
                z *= q[i]**(k*(delta-eps)) * gaussian(i,n,k)
            if not z:
                continue
            weight = (-1)**(d+1) * z
            for j, a in enumerate(F[js]):
                b = weight*a
                for k in range(d+1):
                    f[j+k] = f[j+k] + b
                # F A cancels the last shift of this summand.
                for k in range(d):
                    h[j+k] = h[j+k] + b
        assert h[-1] == zero and h[:-1] == h[:-1][::-1]
        F.append(f)

    n = rank-1
    g = []
    for j in range(n//2+1):
        g.append(h[j] - sum((comb(n-2*k,j-k)*a for k,a in enumerate(g)), zero))
    if len(g) == 3:
        a,b,c = g
        D = b*b - 4*a*c
    else:
        a,b,c,d = g
        D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

    def ev(poly, orders):
        return sum(int(c)*prod_powers(orders, exp) for exp,c in poly.items())
    def prod_powers(orders, exp):
        z = 1
        for t,k in zip(orders,exp):
            z *= (t-2)**k
        return z
    def stats(poly):
        return (len(poly), sum(c<0 for c in poly.values()),
                int(min(poly.values())), tuple(max(e[i] for e in poly) for i in range(m)),
                int(poly.get(origin,0)))

    print("dimensions", dims, "states", len(types), "rank", rank)
    print("stats = (nonzero coefficients, negative coefficients, minimum nonzero coefficient,"
          " multidegree, constant) in q_i-2")
    print("gamma stats:", [stats(a) for a in g])
    print("gamma discriminant stats:", stats(D))
    for orders in (tuple([2]*m), tuple(2**(j+1) for j in range(m))):
        print("orders", orders, "H* ascending", [ev(a,orders) for a in h[:-1]],
              "gamma ascending", [ev(a,orders) for a in g], "disc", ev(D,orders))
    if all(c >= 0 for c in D.values()) and D.get(origin,0)>0:
        print("CERTIFIED: negative-discriminant intervals empty for every fixed choice"
              " of preceding orders >=2, over the whole half-line q_last>=2.")
    else:
        print("negative coefficient sample:", [(e,int(c)) for e,c in D.items() if c<0][:6])
        from sympy import Poly, symbols, oo
        t = symbols("t")
        fixed = ([(2**k,) for k in (1,2,3,4,8,16,32)] if m == 2 else
                 [s for p in (2,3,5) for s in combinations_with_replacement(
                     [p**k for k in (1,2,4,8,16)], 2)])
        exceptions = []
        for s in fixed:
            coeff = [0]*(1+max(e[-1] for e in D))
            for e,c in D.items():
                coeff[e[-1]] += int(c)*prod_powers(s,e[:-1])
            if coeff[0] > 0 and min(coeff) >= 0:
                continue
            P = Poly.from_list(coeff[::-1], t)
            if P.eval(0) <= 0 or P.count_roots(0,oo):
                exceptions.append((s, P.intervals(inf=0), int(P.eval(0))))
        print("fixed slices checked", len(fixed), "exceptions (variable t=q_last-2):", exceptions)

experiment((3,4))
experiment((3,3,3))
```
