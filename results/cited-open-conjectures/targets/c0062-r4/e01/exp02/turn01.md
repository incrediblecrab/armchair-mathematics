```python
from itertools import permutations, product, combinations
from functools import cache
from sympy.polys.rings import ring
from sympy import ZZ

R, t = ring("t", ZZ)
zero, one = R.zero, R.one
G = (2, 3, 2)

def prefixes(a):
    return (a[0], a[0] + a[1], sum(a[:3]))

@cache
def orbit(a):
    return tuple(sorted(set(permutations(a))))

@cache
def tp(d):
    return t**d

def delta_kernel():
    # Key: the amount transferred across each of the three prefix cuts.
    K = {(0, 0, 0): one}
    for i, j in combinations(range(4), 2):
        new = dict(K)
        for g, w in K.items():
            for h in range(1, 1 + min(G[s] - g[s] for s in range(i, j))):
                b = tuple(g[s] + h * (i <= s < j) for s in range(3))
                new[b] = new.get(b, zero) + w * (t - 1) * tp(h - 1)
        K = new
    return K

K = delta_kernel()

def D(target, source, k):
    # [z^target] D_1 m_source. For a fixed shifted variable i, the
    # other three exponents uniquely determine the three transfer amounts.
    ans = zero
    for a in orbit(source):
        for i in range(4):
            left = [a[j] - target[j] for j in range(i)]
            right = [target[j] - a[j] for j in range(i + 1, 4)]
            if any(x < 0 for x in left + right):
                continue
            l = sum(x > 0 for x in left)
            b = sum(x > 0 for x in right)
            ans = ans + (-1)**l * (t - 1)**(l + b) * tp(k*a[i] + len(right) - b)
    return ans

def exact_monic_quotient(f, g):
    terms = sorted((i, c) for (i,), c in g.items())
    m, lc = terms.pop()
    assert lc == 1
    if not f:
        return zero
    a = [0] * (1 + max(i for (i,) in f))
    for (i,), c in f.items():
        a[i] = c
    q = {}
    for i in range(len(a) - 1, m - 1, -1):
        if (v := a[i]):
            q[(i - m,)] = v
            for j, c in terms:
                a[i - m + j] -= v*c
    assert not any(a[:m]), "nonzero polynomial remainder"
    Q = R.from_dict(q)
    assert Q*g == f
    return Q

def run(r, k):
    lam, mu = (r+5, r+1, 4, 0), (r+3, r, 5, 2)
    M = prefixes(mu)
    interval = []
    for g in product(*(range(h + 1) for h in G)):
        p = (0,) + tuple(x+y for x, y in zip(M, g)) + (sum(mu),)
        v = tuple(p[i+1] - p[i] for i in range(4))
        if v[0] >= v[1] >= v[2] >= v[3] >= 0:
            interval.append(v)
    interval.sort(reverse=True)
    assert (interval[0], interval[-1]) == (lam, mu)

    hook = one
    for i, row in enumerate(lam):
        for j in range(1, row+1):
            leg = sum(w >= j for w in lam[i+1:])
            h = k*(row-j) + leg + 1
            hook = hook * sum((tp(d) for d in range(h)), zero)

    def eigen(v):
        return sum((tp(k*x + 3-i) for i, x in enumerate(v)), zero)

    # Carry the normalized integral-form factor throughout the eigenvector
    # recursion; the top monomial then has coefficient hook rather than 1.
    C = {lam: hook}
    for v in interval:
        assert D(v, v, k) == eigen(v)
        if v == lam:
            continue
        num = zero
        for u, c in C.items():
            if all(a >= b for a, b in zip(prefixes(u), prefixes(v))):
                num = num + D(v, u, k)*c
        C[v] = exact_monic_quotient(num, eigen(lam) - eigen(v))

    F = zero
    for v, c in C.items():
        w = zero
        for a in orbit(v):
            g = tuple(x-y for x, y in zip(prefixes(a), M))
            w = w + K.get(g, zero)
        F = F + c*w

    if not F:
        print((r, k), "identically zero", flush=True)
        return
    lo, hi = min(d for (d,) in F), max(d for (d,) in F)
    coeff = [int(F.get((d,), 0)) for d in range(lo, hi+1)]
    neg = [(lo+i, c) for i, c in enumerate(coeff) if c < 0]
    print(dict(r=r, k=k, interval=len(interval), support_bounds=(lo, hi),
               interior_zeros=coeff.count(0), minimum_on_interval=min(coeff),
               edge_coefficients=(coeff[0], coeff[-1]), F_at_1=sum(coeff),
               negative_count=len(neg), first_negative=neg[:1]), flush=True)

for r, k in product((5, 6, 9, 12), (2, 3)):
    run(r, k)
```
