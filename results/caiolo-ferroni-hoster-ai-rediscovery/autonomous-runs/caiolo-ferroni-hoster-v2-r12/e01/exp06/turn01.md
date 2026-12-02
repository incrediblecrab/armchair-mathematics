```python
from functools import cache
from itertools import product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
one, zero = R.one, R.zero

@cache
def gaussian(n, k, side):
    if k == 0 or k == n:
        return one
    z = (u if side == 0 else v) + 2
    return gaussian(n-1, k-1, side) + z**k * gaussian(n-1, k, side)

def gamma(shape):
    h, a, b, r = shape
    side = int(h != 2)
    q, s = u + 2, (v if side else u) + 2
    top = (h, a, b)
    types = sorted((t for t in product(range(h+1), range(a+1), range(b+1))
                    if sum(t) < r), key=sum) + [top]
    flags, mu = {}, {}
    for t in types:
        e, i, j = t
        rank = r if t == top else sum(t)
        F = [zero for _ in range(1 << max(0, rank-1))]
        F[0] = one
        mob = zero if rank else one
        for w in flags:
            f, k, l = w
            if f > e or k > i or l > j:
                continue
            n = (gaussian(e, f, 0) * gaussian(i, k, 0) * gaussian(j, l, side)
                 * q**((e-f)*k) * s**((e-f)*l))
            mob -= n * mu[w]
            if sum(w):
                bit = 1 << (sum(w)-1)
                for m, count in enumerate(flags[w]):
                    F[bit | m] += n * count
        flags[t], mu[t] = F, mob
    beta = flags[top][:]
    for k in range(r-1):
        bit = 1 << k
        for m in range(len(beta)):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [zero for _ in range(1 + (r-1)//2)]
    full = len(beta)-1
    for m in range(1 << (r-2)):
        if not (m & (m << 1)):
            g[m.bit_count()] += beta[full ^ m]
    assert g[0] == (-1)**r * mu[top]
    return g

def discriminant(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def val(P, q, s):
    return int(sum(c*(q-2)**i*(s-2)**j for (i,j), c in P.items()))

def stats(P):
    return dict(terms=len(P), degrees=(max(i for i,j in P), max(j for i,j in P)),
                negative=sum(c < 0 for c in P.values()), minimum=int(min(P.values())),
                constant=int(P.get((0,0), 0)))

def wedge(P):
    # v = u + w, i.e. s >= q; retain v as the formal name for w.
    result = {}
    for (i,j), c in P.items():
        for k in range(j+1):
            m = (i+j-k, k)
            result[m] = result.get(m, 0) + c*comb(j,k)
    return R.from_dict({m:c for m,c in result.items() if c})

for shape in [(0,4,4,6), (1,3,3,7), (1,4,4,7), (2,2,2,6)]:
    g = gamma(shape)
    D = discriminant(g)
    print("shape", shape, "gamma and discriminant at explicit fields:", flush=True)
    for q,s in ([(2,2),(3,3)] if shape[0] == 2 else [(2,2),(2,4),(2,64)]):
        print((q,s), [val(P,q,s) for P in g], val(D,q,s))
    print("D in q-2,s-2:", stats(D), flush=True)
    if shape[0] < 2:
        assert all(D.get((j,i), 0) == c for (i,j),c in D.items())
        if min(D.values()) < 0:
            print("D in q-2,s-q (s >= q):", stats(wedge(D)), flush=True)
    if min(D.values()) < 0:
        fields = ([2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,127,256,1024]
                  if shape[0] != 1 else [2**k for k in range(1,17)])
        pairs = [(q,s) for q in fields for s in fields if
                 (s == q if shape[0] == 2 else q <= s)]
        bad = [(q,s) for q,s in pairs if val(D,q,s) <= 0]
        print("nonpositive discriminants in grid:", bad)
        if bad:
            q,s = bad[0]
            print("first exact gamma and D:", [val(P,q,s) for P in g], val(D,q,s))
```
