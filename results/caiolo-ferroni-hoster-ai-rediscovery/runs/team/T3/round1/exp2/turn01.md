```python
from functools import cache
from itertools import product
from math import gcd, comb
from collections import Counter

@cache
def gaussian(q, n, j):
    if j == 0 or j == n:
        return 1
    return gaussian(q, n-1, j-1) + q**j * gaussian(q, n-1, j)

@cache
def lower(q, u):
    a, b, c = u
    out = []
    for i, j, k in product(range(a+1), range(b+1), range(c+1)):
        v = (i, j, k)
        if v == u or (k == 0 and j != 0):
            continue
        n = q**((a-i)*(j+k) + (b-j)*k)
        n *= gaussian(q, a, i)*gaussian(q, b, j)*gaussian(q, c, k)
        out.append((v, sum(u)-sum(v), n))
    return tuple(out)

@cache
def mobius(q, u):
    if not any(u):
        return 1
    return -sum(n*mobius(q, v) for v, d, n in lower(q, u))

@cache
def chow(q, u):
    r = sum(u)
    if r == 0:
        return (1,), (1,)
    f, correction = [0]*(r+1), [0]*(r+1)
    chain = [(-1)**r * mobius(q, u)] + [0]*(r-1)
    for v, d, n in lower(q, u):
        fv, hv = chow(q, v)
        m = (-1)**d * n
        for j, t in enumerate(fv):
            z = m*t
            correction[j+d] += z
            for l in range(j, j+d+1):
                f[l] -= z
        if d >= 2:
            # Independent Theorem 4.1 check: identify the upper interval.
            mu_upper = ((-1)**d * q**comb(d, 2) if v[2] else
                        mobius(q, (u[0]-v[0], u[1], u[2])))
            weight = m*mu_upper
            for j, t in enumerate(hv):
                for l in range(j+1, j+d):
                    chain[l] += weight*t
    h = [a+b for a, b in zip(f, correction)]
    assert h.pop() == 0
    assert h == chain and h == h[::-1] and min(h) > 0, (q, u, h, chain)
    return tuple(f), tuple(h)

# All Sturm polynomials use ascending integer coefficients. Rescalings
# in pseudo-division are strictly positive, preserving Sturm signs.
def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v//g for v in p]

def negrem(a, b):
    a = a[:]
    while len(a) >= len(b):
        g = gcd(a[-1], b[-1])
        m, n = abs(b[-1])//g, (a[-1]//g)*(1 if b[-1] > 0 else -1)
        offset = len(a)-len(b)
        a = [m*t for t in a]
        for j, t in enumerate(b):
            a[offset+j] -= n*t
        a = primitive(a)
    return [-t for t in a]

def sequence(p):
    s = [primitive(p), primitive([i*p[i] for i in range(1, len(p))])]
    while True:
        t = negrem(s[-2], s[-1])
        if not t:
            return s
        s.append(t)

def sturm_squarefree(h):
    s = sequence(h)
    if len(s[-1]) == 1:
        return s
    a, b = primitive(h), s[-1]
    quotient = [0]*(len(a)-len(b)+1)
    for j in reversed(range(len(quotient))):
        t, rem = divmod(a[j+len(b)-1], b[-1])
        assert rem == 0
        quotient[j] = t
        for i, z in enumerate(b):
            a[i+j] -= t*z
    assert not any(a)
    return sequence(quotient)

def variations(values):
    signs = [z > 0 for z in values if z]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def eval_num(p, a, b):
    return sum(t*a**i*b**(len(p)-1-i) for i, t in enumerate(p))

def all_inside(s, a, b, c, d):
    left = [eval_num(p, a, b) for p in s]
    right = [eval_num(p, c, d) for p in s]
    return bool(left[0] and right[0] and
                variations(left)-variations(right) == len(s[0])-1)

assert chow(2, (0, 2, 1))[1] == (3, 11, 3)  # AG(2,2) = U_{3,4}
counts, bands, bad = Counter(), Counter(), []
qs = (2, 3, 5, 11, 31, 127)
samples = {(6, 2, 1, 4), (6, 127, 1, 4), (12, 2, 4, 8)}
for q in qs:
    for r in range(6, 13):
        for w in range(1, r):
            for k in range(w):
                key = (r, q, k, w)
                h = chow(q, (k, w-k, r-w))[1]
                s = sturm_squarefree(h)
                deg = len(s[0])-1
                vm = variations(p[-1]*(-1)**(len(p)-1) for p in s)
                vp = variations(p[-1] for p in s)
                counts[r, deg, vm, vp] += 1
                if vm-vp < deg:
                    bad.append(key)
                    if len(bad) <= 5:
                        print("NONREAL", key, h, "squarefree degree and variations", deg, vm, vp, flush=True)
                if key in samples:
                    print("SAMPLE (r,q,k,w)", key, "H* ascending", h, "deg,V-,V+", deg, vm, vp, flush=True)
                bands[q, 2] += all_inside(s, -2, 1, -1, 2)
                bands[q, 3] += all_inside(s, -3, 2, -2, 3)
    print("q", q, "all roots in (-2,-1/2), (-3/2,-2/3) respectively:",
          bands[q, 2], bands[q, 3], "of", sum(comb(r, 2) for r in range(6, 13)), flush=True)
print("Histogram (r,deg P,V(-inf),V(+inf)):count", sorted(counts.items()))
print("Total", sum(counts.values()), "nonreal failures", len(bad))
```
