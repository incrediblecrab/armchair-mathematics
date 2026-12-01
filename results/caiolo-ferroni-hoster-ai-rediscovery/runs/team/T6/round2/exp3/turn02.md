```python
from functools import cache
from itertools import product
from math import comb
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, s, t = ring("s,t", ZZ)
one, zero = R.one, R.zero

def component(n, z):
    @cache
    def gaussian(j, i):
        if not 0 <= i <= j:
            return zero
        if i == 0 or i == j:
            return one
        return gaussian(j-1, i-1) + z**i * gaussian(j-1, i)

    @cache
    def count(child, parent):
        i, a = child
        j, b = parent
        if not b:
            return zero if a else gaussian(j, i)
        return gaussian(j-1, i-1) if a else z**i * gaussian(j-1, i)

    return [(i, 0) for i in range(n)] + [(i, 1) for i in range(2, n+1)], count

def flag_gamma(u, v, q, Q):
    left, nl = component(u, q)
    right, nr = component(v, Q)
    types = [(a, b) for a, b in product(left, right)
             if a[1] == b[1] or a[0] == 0 or b[0] == 0]

    def rank(T):
        a, b = T
        return a[0] + b[0] - a[1]*b[1]

    # Count chains in the open lower interval by their exact rank set.
    flags = {}
    for T in sorted(types, key=rank):
        f = {0: one}
        for C, lower in flags.items():
            k = rank(C)
            if not 0 < k < rank(T):
                continue
            n = nl(C[0], T[0]) * nr(C[1], T[1])
            if not n:
                continue
            bit = 1 << (k-1)
            for mask, w in lower.items():
                m = bit | mask
                f[m] = f.get(m, zero) + n*w
        flags[T] = f

    D = u+v-2
    full = (1 << D)-1
    f = flags[((u, 1), (v, 1))]
    beta = [f.get(m, zero) for m in range(1 << D)]
    for i in range(D):
        bit = 1 << i
        for m in range(1 << D):
            if bit & m:
                beta[m] = beta[m] - beta[m ^ bit]

    g = [zero]*4
    for m in range(1 << (D-1)):
        if not m & (m << 1):
            k = m.bit_count()
            g[k] = g[k] + beta[full ^ m]
    assert g[0] == q**comb(u,2)*Q**comb(v,2) - q**comb(u-1,2)*Q**comb(v-1,2)
    return g

at22 = {(3,5): [8064,191436,468642,85590],
        (4,4): [4032,106976,287087,57213],
        (4,5): [65024,2579824,11918886,7241805]}

def certify(u, v, label, q, Q):
    a,b,c,d = g = flag_gamma(u,v,q,Q)
    assert [p.get((0,0), 0) for p in g] == at22[u,v]
    delta = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    print((u,v), label, "poly: bidegree, #positive, #negative, constant, least nonzero coefficient")
    ok = True
    for name,p in zip(("a","b","c","d","disc"), g+[delta]):
        neg = sum(k < 0 for k in p.values())
        const = p.get((0,0), 0)
        print(name, tuple(max(m[i] for m in p) for i in range(2)),
              len(p)-neg, neg, const, min(p.values()))
        ok = ok and neg == 0 and const > 0
    return ok

for u,v in at22:
    if certify(u,v,"q=2+s, Q=2+t",2+s,2+t):
        print("Entire quadrant certified", (u,v), flush=True)
    else:
        lo = certify(u,v,"q=2+s, Q=2+s+t",2+s,2+s+t)
        hi = certify(u,v,"Q=2+s, q=2+s+t",2+s+t,2+s)
        print("Sector certificates:", (u,v), lo, hi, flush=True)
```
