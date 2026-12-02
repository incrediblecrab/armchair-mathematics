```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic
from sympy import Poly, Symbol, ZZ

t = Symbol("t")
start = monotonic()

def sign(v):
    return 1 if v > 0 else -1 if v < 0 else 0

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    a = Poly.from_list(g[::-1], t, domain=ZZ).sqf_part()
    degree = a.degree()
    b = a.diff()
    seq = [a]
    while not b.is_zero:
        seq.append(b)
        exponent = a.degree() - b.degree() + 1
        r = a.prem(b)
        if b.LC() > 0 or exponent % 2 == 0:
            r = -r
        a, b = b, r.primitive()[1]
    return (degree,
            variations(sign(p.LC()) * (-1)**p.degree() for p in seq),
            variations(sign(p.TC()) for p in seq))

def sign_at(g, p, e):
    # Sign at -p*2**e, using only integers.
    v = g[-1]
    if e >= 0:
        q = -(p << e)
        for a in reversed(g[:-1]):
            v = v*q + a
    else:
        bits = -e
        for k, a in enumerate(reversed(g[:-1]), 1):
            v = -p*v + (a << (k*bits))
    return sign(v)

def mesh(g):
    d = len(g)-1
    lo = min(0, g[0].bit_length() - g[1].bit_length() - 2)
    hi = max(0, g[-2].bit_length() - g[-1].bit_length() + 2)
    # Start with powers of two. Refine only by adding previously untested points.
    rows = [[sign_at(g, 1, e)] for e in range(lo, hi+1)]
    for b in range(9):
        D = 1 << b
        if b:
            for k, e in enumerate(range(lo, hi+1)):
                old = rows[k]
                new = [0]*D
                new[::2] = old
                new[1::2] = [sign_at(g, p, e-b) for p in range(D+1, 2*D, 2)]
                rows[k] = new
        signs = [1] + [v for row in rows for v in row] + [(-1)**d]
        if variations(signs) == d:
            return D, lo, hi
    return None

T = [[], [1]]
c = [0, 1]
certified = total_roots = max_density = 0
for n in range(2, 201):
    c = [0] + [c[j-1] + (n-1)*c[j] for j in range(1, n)] + [1]
    delta = [0]*n
    h = [0]*(n-1)
    for j in range(1, n):
        gap = n-j
        for i, a in enumerate(T[j]):
            z = c[j]*a
            h[i] += z
            if gap > 1:
                delta[i+1] += z
                delta[i+gap] -= z
    T.append(list(accumulate(delta))[:-1])
    h = [a+b for a, b in zip(h, T[n])]
    d = n-2
    assert h == h[::-1] and h[0] == factorial(n-1)
    if n == 7:
        assert h == [720,15098,56118,56118,15098,720]
    residual = h[:]
    g = []
    for i in range(d//2 + 1):
        a = residual[i]
        g.append(a)
        for j in range(d-2*i + 1):
            residual[i+j] -= a*comb(d-2*i, j)
    assert not any(residual)
    while len(g) > 1 and g[-1] == 0:
        g.pop()
    if n == 8:
        assert g == [5040,147518,416724,85680]
    if n < 9:
        continue
    cert = mesh(g) if len(g) > 1 and min(g) > 0 else None
    if n <= 20 or cert is None:
        sd, vm, vz = sturm(g)
        if vm-vz != sd:
            print("FIRST FAILURE N =", n, "g ascending =", g,
                  "squarefree degree =", sd, "V(-inf), V(0) =", (vm,vz), flush=True)
            break
        if n in (9,10,20) or cert is None:
            print("N =", n, "Sturm (squarefree degree,V(-inf),V(0)) =", (sd,vm,vz),
                  "g ascending =" if n <= 10 else "", g if n <= 10 else "", flush=True)
    if cert:
        max_density = max(max_density, cert[0])
    certified += 1
    total_roots += len(g)-1
    if n % 25 == 0:
        print("through", n, "last mesh (subdivisions/octave,lo,hi) =", cert,
              "elapsed seconds =", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 235:
        break
print("certified N=9.."+str(8+certified), "cases =", certified,
      "negative gamma roots with multiplicity =", total_roots, "largest mesh density =", max_density)
```
