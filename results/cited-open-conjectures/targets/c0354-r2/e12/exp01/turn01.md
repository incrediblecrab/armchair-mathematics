```python
from collections import Counter
from itertools import combinations
from math import comb
import sympy as sp

def pref(t, r):
    return (t & ((1 << r) - 1)).bit_count()

def cuts(s, a, b):
    x, t, y = a
    X, u, Y = b
    for r in range(s + 1):
        h = pref(t, r) + pref(u, r)
        if h - r >= x + X and s - r - t.bit_count() - u.bit_count() + h >= y + Y:
            yield r

def tail_core(p, i):
    return sum(comb(p + 2*i, j) for j in range(i + 1))

def evaluate(s):
    m = s // 2
    types = [(x,t,y) for x in range(s+1) for y in range(s+1)
             for t in range(1 << s) if next(cuts(s,(x,t,y),(x,t,y)), None) is not None]
    assert all(x+y <= m for x,t,y in types)
    low = [v for v in types if v[0]+v[2] < m]
    top = [v for v in types if v[0]+v[2] == m]
    assert set(top) == {(x,(1 << (2*x+e))-1,m-x) for x in range(m+1) for e in (0,1)}
    for a in top:
        x,t,y = a
        r = t.bit_count()
        for b in types:
            X,u,Y = b
            h = pref(u,r)
            assert bool(list(cuts(s,a,b))) == (h >= x+X and s-r-u.bit_count()+h >= y+Y)
    for a,b in combinations(top,2):
        if a[0] > b[0]:
            a,b = b,a
        x,t,y = a
        X,u,Y = b
        adjacent = (X == x+1 and t.bit_count() == 2*x+1 and u.bit_count() == 2*x+2)
        assert bool(list(cuts(s,a,b))) == (x == X or adjacent)
        if x != X and not adjacent:
            continue
        left = 2*x if x == X else 2*x+2
        right = 2*x+1
        holes = left//2
        for v in types:
            i,z,j = v
            in_cores = i+left-pref(z,left) <= holes and j+z.bit_count()-pref(z,right) <= y
            assert in_cores == (bool(list(cuts(s,a,v))) and bool(list(cuts(s,b,v))))

    def counts(vs):
        return Counter((x,y) for x,t,y in vs)

    L = counts(low)
    print("s",s,"lower trace counts by (x,y):",sorted(L.items()),"top:",len(top))
    z = sp.symbols("z")
    def B(z,i):
        return sp.prod(z-j for j in range(i))/sp.factorial(i)
    # p <= q. Outside this cutoff, L(p,q) <= L(q,q) <= endpoint product / 2.
    diff = sum(B(z+2*m,j) for j in range(m+1)) - sum(
        c*B(z,i)*B(z,j) for (i,j),c in L.items())
    Q = 2
    polynomial = sp.Poly(diff,z)
    while min(polynomial.shift(Q).all_coeffs()) < 0:
        Q += 1
    print("q cutoff inclusive:",Q,"coefficients of endpoint/2 - L(q,q) at q=Q+z:",
          polynomial.shift(Q).all_coeffs())

    near = [(a,counts(v for v in low if list(cuts(s,a,v)))) for a in top]
    filtered = []
    remaining = []
    ties = []
    for q in range(2,Q):
        for p in range(2,q+1):
            w = {(i,j):comb(p,i)*comb(q,j) for i in range(m+1) for j in range(m+1-i)}
            products = [2*tail_core(p,i)*tail_core(q,m-i) for i in range(m+1)]
            M = max(products)
            Lv = sum(c*w[k] for k,c in L.items())
            if 2*Lv <= M:
                continue
            filtered.append((p,q))
            if any(v == u == M for v,u in zip(products,products[1:])):
                ties.append((p,q))
            U = max([Lv] + [w[a[0],a[2]] + sum(c*w[k] for k,c in cnt.items())
                            for a,cnt in near if w[a[0],a[2]]])
            if U > M:
                remaining.append((p,q,M,Lv,U))
    print("residual 2L>M:",len(filtered),"max q:",max((q for p,q in filtered),default=None),
          "adjacent ties:",len(ties),ties[:20])
    print("still open after summing compatible lower neighbors:",len(remaining),
          "first and last:",remaining[:8],remaining[-2:])

for s in (5,7):
    evaluate(s)
```
