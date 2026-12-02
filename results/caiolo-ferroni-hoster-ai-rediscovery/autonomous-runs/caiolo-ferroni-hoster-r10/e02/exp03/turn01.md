```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, prod
import sympy as sp

t = sp.symbols("t")
ms = (2, 3, 8, 32)

@cache
def S(n, b):
    if n == b == 0:
        return 1
    if b <= 0 or b > n:
        return 0
    return b*S(n-1, b) + S(n-1, b-1)

@cache
def empty_zero_counts(n, k, b):
    q = n-k
    counts = tuple(
        comb(q, u)*sum((-1)**j * comb(q-u, j) * S(n-u-j, b-u-j)
                       for j in range(min(q-u, b-u)+1))
        for u in range(min(q, b)+1)
    )
    assert min(counts) >= 0 and sum(counts) == S(n, b)
    return counts

def solve(m, N):
    H = {(0, 0): (1,)}
    for n in range(1, N+1):
        for k in range(1 if n == 1 else 0, n+1):
            h = [0]*n + [(-1)**n]  # V_{bottom,top}
            for b in range(n):
                d = n-b
                dest = Counter()
                for u, count in enumerate(empty_zero_counts(n, k, b)):
                    if count:
                        dest[b-u] += count*m**d
                dest[b] += sum((k if z == 1 else comb(n, z)) *
                               S(n-z, b)*m**(d-z) for z in range(1, d+1))
                if b == 0:
                    assert dest == {0: 1}
                for marks, count in dest.items():
                    if not count:
                        continue
                    weight = -(-1)**d * count
                    for i, c in enumerate(H[b, marks]):
                        for j in range(d+1):
                            h[i+j] += weight*c
            assert h.pop() == 0 and h == h[::-1]
            # Independent check: absolute characteristic constant term.
            assert h[0] == prod(1+i*m for i in range(n-1))*((n-1)*(m-1)+k)
            H[n, k] = tuple(h)
    return H

def gamma(h):
    a = list(h)
    d = len(a)-1
    g = []
    for j in range(d//2+1):
        c = a[j]
        g.append(c)
        for i in range(d-2*j+1):
            a[i+j] -= c*comb(d-2*j, i)
    assert not any(a) and min(g) >= 0 and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ).sqf_part()
    chain = [p]
    if p.degree():
        chain.append(p.diff().primitive()[1])
    while len(chain) >= 2:
        a, b = chain[-2:]
        r = a.prem(b)
        if r.is_zero:
            break
        # prem(a,b) = LC(b)^(deg(a)-deg(b)+1) times the rational remainder.
        s = (-1 if b.LC() < 0 else 1)**(a.degree()-b.degree()+1)
        chain.append(((-s)*r).primitive()[1])
    vm = variations([(-1)**q.degree()*q.LC() for q in chain])
    vz = variations([q.nth(0) for q in chain])
    vp = variations([q.LC() for q in chain])
    return p.degree(), vm, vz, vp

def sign_at(g, f):
    a, den = g[-1], 1
    for c in reversed(g[:-1]):
        den *= f.denominator
        a = a*f.numerator + c*den
    return (a > 0) - (a < 0)

def separators(polys):
    # From 0 toward -infinity, find d-1 shared rational separators.
    d = len(polys[0])-1
    if any(len(g) != d+1 or min(g[0], g[-1]) <= 0 for g in polys):
        return None
    for subdivisions in (1, 8, 64):
        found = []
        want = -1
        for e in range(-48, 17):
            base = Fraction(2)**e
            for j in range(subdivisions):
                f = -base*Fraction(subdivisions+j, subdivisions)
                if all(sign_at(g, f) == want for g in polys):
                    found.append(str(f))
                    want = -want
                    if len(found) == d-1:
                        return found
    return None

G = {}
summary = Counter()
failures = []
for m in ms:
    H = solve(m, 18)
    for n in range(9, 19):
        for k in range(n+1):
            h = H[n, k]
            assert all(n*v == (n-k)*a+k*b
                       for v, a, b in zip(h, H[n, 0], H[n, n]))
            g = G[n, k, m] = gamma(h)
            sf, vm, vz, vp = sturm(g)
            d, neg, real = len(g)-1, vm-vz, vm-vp
            summary["endpoint" if k in (0, n) else "interior",
                    d, sf, neg, real] += 1
            if neg != sf:
                failures.append(((n, k, m), g, (sf, vm, vz, vp)))

print("Grid size, all coefficientwise affinity checks passed:", len(G))
print("Counts by (group, degree, square-free degree, negative roots, real roots):")
for key, count in sorted(summary.items()):
    print(key, count)
print("Failures:", len(failures))
for row in failures[:5]:
    print("CANDIDATE (n,k,m), gamma low-to-high, (sf,V(-inf),V(0),V(+inf)):", row)
for key in ((9, 4, 2), (18, 9, 32)):
    print("Example:", key, G[key], sturm(G[key]))
for n in range(9, 19):
    common = separators([G[n, k, m] for m in ms for k in (0, n)])
    if common is not None:
        print("Shared separators between 0 and -inf, all four m:", n, common)
    else:
        print("Separators by m:", n,
              {m: separators([G[n, 0, m], G[n, n, m]]) for m in ms})
```
