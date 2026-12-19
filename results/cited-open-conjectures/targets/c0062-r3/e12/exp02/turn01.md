```python
from collections import Counter
from functools import cache
from itertools import groupby, zip_longest
from math import comb

def parts(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for p in parts(n-a, a):
            yield (a,) + p

def dominates(p, q):
    gap = 0
    for a, b in zip_longest(p, q, fillvalue=0):
        gap += a-b
        if gap < 0:
            return False
    return gap == 0

@cache
def cols(p):
    return tuple(sum(a >= j for a in p) for j in range(1, p[0]+1))

def extensions(p, r, height):
    blocks = [(a, len(tuple(g))) for a, g in groupby(p)]
    def walk(i, left, prefix):
        if i == len(blocks):
            if len(p)+left <= height:
                yield prefix + (1,)*left
            return
        a, m = blocks[i]
        for j in range(min(m, left)+1):
            yield from walk(i+1, left-j, prefix+(a+1,)*j+(a,)*(m-j))
    yield from walk(0, r, ())

def graph(rho, height):
    first, *rest = cols(rho)
    start = (1,)*first
    states = {start}
    layers = []
    for r in rest:
        layer = {p: tuple(extensions(p, r, height)) for p in states}
        layers.append(layer)
        states = {q for qs in layer.values() for q in qs}
    assert rho in states
    return start, layers

def compact(c):
    return tuple(sorted((e, m) for e, m in c.items() if m))

@cache
def pieri(p, v, k):
    # Exponent m at e denotes the factor (1-t**e)**m.
    # k=None denotes q=0, not q=1.
    cp, cv = cols(p), cols(v)
    new = {j for j in range(len(cv))
           if cv[j] != (cp[j] if j < len(cp) else 0)}
    c = Counter()
    for i, a in enumerate(p):
        if a != v[i]:
            continue
        for j in new:
            if j >= a:
                continue
            arm = a-1-j
            old, now = cp[j]-1-i, cv[j]-1-i
            if k is None:
                if arm == 0:
                    c[now+1] += 1
                    c[old+1] -= 1
            else:
                c[k*arm+now+1] += 1
                c[k*arm+old+1] -= 1
                c[k*(arm+1)+old] += 1
                c[k*(arm+1)+now] -= 1
    if k is None:
        # Independently check the Hall-Littlewood weight against (6.6).
        g = Counter()
        for j in new:
            m = cv[j] - (cv[j+1] if j+1 < len(cv) else 0)
            r = cv[j] - (cp[j] if j < len(cp) else 0)
            assert 0 < r <= m
            for i in range(1, r+1):
                g[m-r+i] += 1
                g[i] -= 1
        assert compact(c) == compact(g)
    return compact(c)

def apply_factors(f, factors):
    f = f.copy()
    for e, m in factors:
        assert e > 0
        if e >= len(f):
            continue
        for _ in range(max(m, 0)):
            f[e:] = [y-x for x, y in zip(f, f[e:])]
        for _ in range(max(-m, 0)):
            for i in range(e, len(f)):
                f[i] += f[i-e]
    return f

def pull(start, layers, terminal, k):
    # Apply the elementary-product row to a terminal column vector.
    values = terminal
    for layer in reversed(layers):
        prev = {}
        for p, vs in layer.items():
            total = None
            for v in vs:
                if v not in values:
                    continue
                z = apply_factors(values[v], pieri(p, v, k))
                total = z if total is None else [x+y for x, y in zip(total, z)]
            if total is not None:
                prev[p] = total
        values = prev
    return values.get(start)

def run(h):
    la = (5,4,2) + (1,)*(h-3)
    mu = (3,3,3,2) + (1,)*(h-3)
    n = sum(la)
    assert sum(mu) == n
    interval = []
    for ell in range(len(la), len(mu)+1):
        for tail in parts(n-ell, n-ell):
            p = tuple(a+1 for a in tail) + (1,)*(ell-len(tail))
            if dominates(la, p) and dominates(p, mu):
                interval.append(p)
    interval.sort()
    assert interval[0] == mu and interval[-1] == la
    graphs = {p: graph(p, len(mu)) for p in interval}
    print("height", h, "interval rows", len(interval), flush=True)
    for k in (h-1, h, h+1):
        U = 17*k + comb(h+1, 2) + 9
        # The extra n terms also check termination after normalization.
        zero = [0]*(U+n+1)
        one = zero.copy()
        one[0] = 1
        x = {}
        for p in interval:
            start, layers = graphs[p]
            if p == mu:
                assert pull(start, layers, {mu: one}, k) == one
            rhs = pull(start, layers, {mu: one}, None)
            off = pull(start, layers, x, k)
            x[p] = [a-b for a, b in zip(rhs or zero, off or zero)]
        H = Counter({1: -n})
        for i, row in enumerate(la):
            for j in range(row):
                H[k*(row-1-j)+cols(la)[j]-i] += 1
        C = apply_factors(x[la], compact(H))
        assert not any(C[U+1:]), (h, k, "nonzero beyond degree bound")
        C = C[:U+1]
        support = [i for i, a in enumerate(C) if a]
        neg = [(i, a) for i, a in enumerate(C) if a < 0]
        if support:
            lo, hi = support[0], support[-1]
            mid = (lo+hi)//2
            print("h,k,U", (h,k,U), "support endpoints", (lo,hi),
                  "interior zeros", hi-lo+1-len(support),
                  "endpoint values", (C[lo],C[hi]), "negative count", len(neg),
                  "first negative", neg[:1], "midpoint", (mid,C[mid]),
                  "sum", sum(C), flush=True)
        else:
            print("h,k,U", (h,k,U), "identically zero", flush=True)

for h in (12,18,24):
    run(h)
```
