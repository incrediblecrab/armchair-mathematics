```python
from collections import Counter
from functools import cache
from math import comb, gcd

@cache
def column(b, h):
    return comb(b + h, h), comb(b + h - 1, h - 1) if h else 0

def insert_block(F, r):
    # Coefficient of u^r in F(U,V,W), by the three-column determinant.
    G = Counter()
    for a, count in F.items():
        for h0 in range(r + 1):
            for h1 in range(r - h0 + 1):
                h = (h0, h1, r - h0 - h1)
                b = tuple(a[s] + r - 2*h[s] for s in range(3))
                if min(b) < 0:
                    continue
                (d, u), (e, v), (f, w) = map(column, b, h)
                det = d*e*f - d*v*w - e*u*w - f*u*v - 2*u*v*w
                assert det >= 0
                if det:
                    G[b] += count * det
    K = sum(next(iter(F)))
    assert sum(G.values()) * (K + 2*r) == sum(F.values()) * K * comb(K + 2*r, r)
    return G

def insert_singleton(F):
    # Independent check: choose its parent and apply x->yz, y->xz, or z->xy.
    G = Counter()
    for a, count in F.items():
        for s, choices in enumerate(a):
            if choices:
                b = tuple(v + 1 - 2*(j == s) for j, v in enumerate(a))
                G[b] += choices * count
    return G

def primitive(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    g = gcd(*p)
    return [v // g for v in p] if g > 1 else p

def neg_remainder(a, b):
    # Every normalization uses a positive factor, preserving Sturm signs.
    r = list(a)
    while len(r) >= len(b):
        shift = len(r) - len(b)
        g = gcd(r[-1], b[-1])
        scale = abs(b[-1]) // g
        mult = r[-1] // g * (1 if b[-1] > 0 else -1)
        r = [scale*v for v in r]
        for j, v in enumerate(b):
            r[shift+j] -= mult*v
        r = primitive(r)
    return [-v for v in r]

def chain(p):
    seq = [p]
    if len(p) > 1:
        seq.append(primitive([j*p[j] for j in range(1, len(p))]))
        while len(seq[-1]) > 1:
            rem = neg_remainder(seq[-2], seq[-1])
            if not rem:
                break
            seq.append(rem)
    return seq

def exact_quotient(a, b):
    a = list(a)
    q = [0] * (len(a) - len(b) + 1)
    for s in reversed(range(len(q))):
        q[s], rem = divmod(a[s + len(b) - 1], b[-1])
        assert rem == 0
        for j, v in enumerate(b):
            a[s+j] -= q[s]*v
    assert not any(a)
    return primitive(q)

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def certificate(coeff):
    p = primitive(coeff)
    if not p:
        return None
    seq = chain(p)
    sf = exact_quotient(p, seq[-1]) if len(seq[-1]) > 1 else p
    if sf != p:
        seq = chain(sf)
    assert len(seq[-1]) == 1
    vm = variations(s[-1] * (-1)**(len(s)-1) for s in seq)
    vz = variations(s[0] for s in seq)
    vp = variations(s[-1] for s in seq)
    return (len(p)-1, len(sf)-1, vm, vz, vp)

print("Certificate format: (degree, square-free degree, V(-inf), V(0), V(+inf))")
for r in range(3, 7):
    F = Counter({(1, 0, 0): 1})
    stats = Counter()
    for k in range(1, min(12, 60 // r) + 1):
        F = insert_block(F, r)
        n = k*r
        m = n // 2
        if k < 2 or n % 2 or m < 7:
            continue
        stats["prefixes"] += 1
        singleton = insert_singleton(F)
        for i in range(1, m - 5):
            d = m - i + 1
            f = [F[2*i+1, 2*j, 2*(d-1-j)] for j in range(d)]
            prev = [F[2*i-1, 2*j, 2*(d-j)] for j in range(d+1)]
            A = [(2*i+1)*v for v in f]
            B = [2*((d-j)*prev[j] + (j+1)*prev[j+1]) for j in range(d)]
            P = [a+b for a, b in zip(A, B)]
            direct = [singleton[2*i, 2*j+1, 2*(d-1-j)+1] for j in range(d)]
            assert P == direct and P == P[::-1] and P[0] > 0
            c = certificate(P)
            deg, sfdeg, vm, vz, vp = c
            stats["slices"] += 1
            stats["degree_sum"] += deg
            stats["distinct_negative_sum"] += vm - vz
            stats["repeated_slices"] += deg != sfdeg
            stats["max_degree"] = max(stats["max_degree"], deg)
            if vm - vp < sfdeg:
                stats["hits"] += 1
                print("HIT", (r,)*k + (1,), "i", i, "P ascending", P, "cert", c,
                      "summand certificates", certificate(A), certificate(B), flush=True)
            if (r, k, i) == (4, 4, 2):
                print("Example", (r,)*k + (1,), "i", i, "P ascending", P, "cert", c)
    print("r =", r, dict(stats), "hits =", stats["hits"], flush=True)
```
