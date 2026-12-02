```python
from itertools import product, combinations_with_replacement
from fractions import Fraction
from math import comb, gcd
import numpy as np

def partitions(n, cap):
    if not n:
        yield ()
    for j in range(min(n, cap), 0, -1):
        for rest in partitions(n-j, j):
            yield (j,) + rest

def gamma_tensor(part):
    # Coefficients in z_i = m_i-2. The two empty states select 1 or z_i.
    k, r = sum(part), sum(part)+2
    groups = tuple(j for j, n in enumerate(part) for _ in range(n))
    rows = [[] for _ in range(r+1)]
    H = np.zeros((4**k, r+1), dtype=object)
    for idx, s in enumerate(product(range(4), repeat=k)):
        full = {groups[i] for i in range(k) if s[i] == 3}
        single = {groups[i] for i in range(k) if s[i] == 2}
        if full & single or (len(full) >= 2 and single):
            continue
        f = sum(v >= 2 for v in s) + min(2, len(full))
        rows[f].append(idx)
        if 1 not in s:
            H[idx, r-f] = (-1)**(r-f)
    # Descending solve of K H = B. Each axis applies the extension counts
    # E <- E+(2+z_i)S+F, S <- S+F. Full legs never acquire a factor.
    for j in range(r, 0, -1):
        A = np.zeros_like(H)
        A[rows[j]] = H[rows[j]]
        V = A.reshape((4,)*k + (r+1,))
        for i in range(k):
            W = np.moveaxis(V, i, 0)
            W[0] += 2*W[2] + W[3]
            W[1] += W[2]
            W[2] += W[3]
        for f in range(j):
            d = j-f
            C = np.cumsum(A[rows[f]], axis=1)
            C[:, d+1:] -= C[:, :-d-1].copy()
            H[rows[f]] -= (-1)**d * C
    h = H.reshape((4,)*k + (r+1,))[(slice(0, 2),)*k]
    assert not np.any(h[..., r]) and np.array_equal(h[..., :r], h[..., :r][..., ::-1])
    p = (r-1)//2
    G = h[..., :p+1].copy()
    for j in range(p+1):
        for i in range(j):
            G[..., j] -= comb(r-1-2*i, j-i) * G[..., i]
    # Independent constant-term check: count the arrangement complement
    # over large finite fields, separating zero, special, and other directions.
    for b in product(range(2), repeat=k):
        w = sum(b)
        touched = {g for g, v in zip(groups, b) if v}
        mu_abs = int(w == 0) + (len(part)-1)*2**(k-w)
        mu_abs -= sum(2**(k-w-n) for j,n in enumerate(part) if j not in touched)
        assert G[b][0] == mu_abs
    return G

def disc3(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    v = gcd(*a)
    return [t//v for t in a]

def sturm_negative(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1, len(a))])
    S = [a]
    while b:
        S.append(b)
        while len(a) >= len(b):
            shift = len(a)-len(b)
            c, v = a[-1]*(1 if b[-1] > 0 else -1), abs(b[-1])
            a = [v*t for t in a]
            for i,t in enumerate(b):
                a[shift+i] -= c*t
            a = primitive(a)
        a,b = b, [-t for t in a]
    def variations(vals):
        vals = [v for v in vals if v]
        return sum((x < 0) != (y < 0) for x,y in zip(vals, vals[1:]))
    return variations([s[-1]*(-1)**(len(s)-1) for s in S])-variations([s[0] for s in S])

def reps(part):
    choices = [tuple(combinations_with_replacement(range(4), n)) for n in part]
    for blocks in product(*choices):
        if all(part[i] != part[i-1] or blocks[i-1] <= blocks[i] for i in range(1,len(part))):
            yield sum(blocks, ())

def hom(g, t):
    a,b = -t.numerator,t.denominator
    return sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))

def separators(polys, p):
    # A sign shared by every shifted monomial coefficient holds for all m_i>=2.
    grid = sorted({Fraction(j, 2**e) for j in range(1,65) for e in range(13)}
                  | {Fraction(2**e) for e in range(7,15)})
    out = [(Fraction(0), min(g[0] for g in polys))]
    for i in range(1, p+1):
        band = []
        for t in grid:
            if t <= out[-1][0]:
                continue
            v = min((-1)**i * hom(g,t) for g in polys)
            if v > 0:
                band.append((t,v))
            elif band:
                break
        if not band:
            return out
        out.append(min(band, key=lambda tv: (tv[0].numerator+tv[0].denominator, tv[0].denominator)))
    return out

M = (2,3,8,64)
for k in (5,7):
    p = (k+1)//2
    allpolys, total, failures = set(), 0, []
    for part in partitions(k,k):
        if not 3 <= len(part) < k:
            continue
        G = gamma_tensor(part)
        polys = {tuple(row) for row in G.reshape(-1,p+1)}
        allpolys.update(polys)
        V = G
        for i in range(k):
            C,L = np.moveaxis(V,i,0)
            V = np.stack([C+(m-2)*L for m in M], axis=i)
        count = 0
        mindisc = None
        for ix in reps(part):
            g = tuple(V[ix])
            count += 1
            if p == 3:
                delta = disc3(g)
                mindisc = delta if mindisc is None else min(delta,mindisc)
                simple_negative = min(g)>0 and delta>0
            else:
                simple_negative = g[-1]>0 and sturm_negative(g)==p
            if not simple_negative:
                failures.append((part, tuple(M[i] for i in ix), g))
        total += count
        print("partition", part, "grid", count, "all-2 Gamma", tuple(V[(0,)*k]),
              "min cubic disc" if p==3 else "shifted coefficient polynomials",
              mindisc if p==3 else len(polys), flush=True)
    print("rank", k+2, "total", total, "not simple negative", len(failures), failures[:3])
    print("all-size certificate: distinct coefficient polynomials", len(allpolys),
          "(t, minimum signed cleared coefficient) at y=-t:",
          [(str(t),v) for t,v in separators(allpolys,p)], flush=True)
```
