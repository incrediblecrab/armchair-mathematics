```python
from functools import cache
from itertools import product
from math import comb, factorial
import sympy as s
from sympy.polys.rings import ring

R, U, V = ring("U,V", s.QQ)
one, zero = R.one, R.zero
q, m = U + 2, V + 5

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

@cache
def choose_m(k):
    p = one
    for i in range(k):
        p *= m-i
    return p * s.QQ(1, factorial(k))

def gamma(r, sides):
    planes = sides is None
    if planes:
        proper = [(t, l) for t in range(3) for l in range(r-t)
                  if 0 < t+l < r]
    else:
        proper = [a for a in product(range(3), *(range(n+1) for n in sides))
                  if 0 < sum(a) < r]

    @cache
    def children(parent, rank):
        ans = []
        for child in proper:
            if sum(child) != rank:
                continue
            t = 2 if parent is None else parent[0]
            u, *b = child
            if u > t:
                continue
            p = gaussian(t, u) * q**((t-u)*sum(b))
            if planes:
                k, = b
                if parent is None:
                    p *= choose_m(k)
                elif k <= parent[1]:
                    p *= comb(parent[1], k)
                else:
                    continue
            else:
                a = sides if parent is None else parent[1:]
                if any(j > i for i, j in zip(a, b)):
                    continue
                for i, j in zip(a, b):
                    p *= gaussian(i, j)
            ans.append((child, p))
        return ans

    @cache
    def flags(parent, mask):
        if not mask:
            return one
        j = mask.bit_length()
        rest = mask ^ (1 << (j-1))
        return sum((n * flags(child, rest) for child, n in children(parent, j)), zero)

    full = (1 << (r-1))-1
    beta = [flags(None, a) for a in range(full+1)]
    for j in range(r-1):
        bit = 1 << j
        for a in range(full+1):
            if a & bit:
                beta[a] = beta[a] - beta[a ^ bit]
    g = [zero for _ in range((r-1)//2+1)]
    for a in range(1 << (r-2)):
        if not (a & (a << 1)):
            k = a.bit_count()
            g[k] = g[k] + beta[full ^ a]
    return g

def discriminant(g):
    if len(g) == 3:
        a,b,c = g
        return b*b - 4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*d*b**3 - 4*a*c**3 - 27*a*a*d*d + 18*a*b*c*d

def stats(p):
    return (max(i for i,j in p), max(j for i,j in p), len(p),
            sum(c < 0 for c in p.values()), min(p.values()), p.get((0,0), 0))

def at(p, Q, M):
    return sum(c*(Q-2)**i*(M-5)**j for (i,j),c in p.items())

us, vs = U.as_expr(), V.as_expr()
Q, M = s.symbols("q m")
for name, r, sides in [("PG3+PG3", 6, (2,2)), ("trunc7 PG3+PG5", 7, (2,4)),
                        ("trunc6 m planes", 6, None)]:
    g = gamma(r, sides)
    D = discriminant(g)
    print("\n", name)
    print("gamma at q=2, m=5:", [p.get((0,0),0) for p in g])
    print("shifted polynomial stats: (deg_U,deg_V,nonzero,negative,min_nonzero,constant)")
    print("gamma:", [stats(p) for p in g])
    print("discriminant:", stats(D))
    if sides is not None:
        print("gamma in q:", [s.factor(p.as_expr().subs(us,Q-2)) for p in g])
    else:
        print("gamma in m at q=2:",
              [s.factor(p.as_expr().subs({us:0, vs:M-5})) for p in g])
    if any(c < 0 for c in D.values()):
        orders = sorted({int(p)**e for p in s.primerange(2,258) for e in range(1,32)
                         if int(p)**e <= 257 or p == 2})
        ms = [5] if sides is not None else [*range(5,101), 200, 500, 1000, 10000, 10**6]
        hit = next(((a,b) for a in orders for b in ms if at(D,a,b)<0), None)
        print("negative admissible specialization:", hit)
        if hit:
            print("gamma and discriminant there:", [at(p,*hit) for p in g], at(D,*hit))
```
