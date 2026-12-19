```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations
from math import comb
from sympy.polys.rings import ring
from sympy import ZZ

# Recompute the same two layers without truncating t. Use Jacobi-Trudi
# determinants for the Schur operators instead of inverting the h-to-m matrix.
R, t = ring("t", ZZ)
one, zero = R.one, R.zero

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((v,) + a for v in range(min(n, cap), 0, -1)
                 for a in parts(n-v, v))

@cache
def down(a, j):
    if j == 0:
        return (a,)
    out = set()
    for i, x in enumerate(a):
        if i+1 == len(a) or x > a[i+1]:
            b = a[:i] + ((x-1,) if x > 1 else ()) + a[i+1:]
            out.update(down(b, j-1))
    return tuple(sorted(out))

def contains(a, b):
    return len(a) >= len(b) and all(x >= y for x, y in zip(a, b))

def delta(a, b):
    return sum(a) - sum(map(min, a, b))

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k) + t**(n-k)*gaussian(n-1, k-1)

@cache
def pieri(a, b, vertical):
    if not contains(a, b):
        return zero
    bb = b + (0,)*(len(a)-len(b))
    w = one
    if vertical:
        if any(x-y > 1 for x, y in zip(a, bb)):
            return zero
        for v, k in Counter(x for x, y in zip(a, bb) if x != y).items():
            w = w * gaussian(a.count(v), k)
    else:
        if any(x > y for x, y in zip(a[1:], bb)):
            return zero
        for v in set(b):
            if b.count(v) > a.count(v):
                w = w * (1-t**b.count(v))
    return w

@cache
def strip_product(a, b, sizes, vertical):
    if not sizes:
        return one if a == b else zero
    if len(sizes) == 1:
        return pieri(a, b, vertical)
    return sum((pieri(a, g, vertical)*strip_product(g, b, sizes[1:], vertical)
                for g in down(a, sizes[0]) if contains(g, b)
                and pieri(a, g, vertical)), zero)

@cache
def jt(rho):
    ans = Counter()
    for perm in permutations(range(len(rho))):
        indices = [v-i+perm[i] for i, v in enumerate(rho)]
        if min(indices) >= 0:
            inv = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
            ans[tuple(sorted(filter(None, indices), reverse=True))] += (-1)**inv
    return tuple((s, c) for s, c in ans.items() if c)

@cache
def schur_strip(a, b, rho, vertical):
    # Horizontal: s_rho^perp. Vertical: multiply by s_(rho').
    return sum((c*strip_product(a, b, s, vertical) for s, c in jt(rho)), zero)

@cache
def gram(a, b, j):
    ans = zero
    for g in down(a, j):
        if contains(b, g):
            for rho in parts(j, j):
                ans = ans + schur_strip(a, g, rho, False)*schur_strip(b, g, rho, True)
    return (-1)**j * ans

for p, (m, u, v, ratio) in enumerate((
        (16, 2, 2, 3-3*t**3-2*t**4),
        (20, 4, 2, 3+2*t-3*t**3-4*t**4-2*t**5),
        (24, 4, 4, (1+t+t**2)*(3-t-2*t**3-2*t**4))), 1):
    L = (6,)*3+(4,)*p+(2,)*p
    M = (5,)*3+(4,)*p+(2,)*p+(1,)*3
    n = sum(L)
    pool = [a for a in parts(n, 6) if delta(L, a)+delta(a, M) <= 4
            and all(x >= y for x, y in zip(accumulate(L), accumulate(a)))]

    @cache
    def U(b, h):
        if not h:
            return one if b == L else zero
        if b == L or delta(L, b) > h:
            return zero
        return -sum((U(a, h-j)*gram(a, b, j) for j in range(1, h+1)
                     for a in pool if delta(L, a) <= h-j and delta(a, b) <= j
                     and U(a, h-j)), zero)

    assert all(not U(M, h) for h in range(3))
    hook0, hook1_ratio = one, zero
    for i, x in enumerate(L):
        for col in range(1, x+1):
            leg1 = 1+sum(y >= col for y in L[i+1:])
            if col == x:
                hook0 = hook0*(1-t**leg1)
            if col == x-1:
                hook1_ratio = hook1_ratio-t**leg1
    B3 = hook0*U(M, 3)
    B4 = hook0*(U(M, 4)+hook1_ratio*U(M, 3))
    F = (1+t)**u*(1+t+t**2)**v
    assert B3 == (1-t)**(n-m)*F and B4 == B3*ratio
    negmass = sum(-int(x) for x in ratio.values() if x < 0)

    @cache
    def c3(r):
        return sum(int(x)*comb(r-i+m-1, m-1) for (i,), x in F.items() if i <= r)

    def c4(r):
        return sum(int(x)*c3(r-i) for (i,), x in ratio.items() if i <= r)

    # For r<k, c3(k+r) >= m*c3(r): for each denominator coefficient
    # at degree s, the m maps a -> 2*a+e_i on weak compositions have
    # disjoint images at degree 2s+1. Its coefficients are nondecreasing.
    # Meanwhile c4(r) >= -negmass*c3(r), also by monotonicity.
    assert m > negmass
    print("p, exact B3/B4 degrees, denominator exponent, negative mass, all-k margin:",
          p, (B3.degree(), B4.degree()), m, negmass, m-negmass)
    for k in (11, 23, 47):
        x = [c3(r) for r in range(k)]
        y = [c3(k+r)+c4(r) for r in range(k)]
        print("k, preceding (min,d), collision (min,d):", k,
              (min(x), 3*k+x.index(min(x))), (min(y), 4*k+y.index(min(y))))
    r = next(i for i in range(1000) if c4(i) < 0)
    print("first negative isolated C4 coefficient (offset,value):", r, c4(r), flush=True)
    U.cache_clear()
    c3.cache_clear()
```
