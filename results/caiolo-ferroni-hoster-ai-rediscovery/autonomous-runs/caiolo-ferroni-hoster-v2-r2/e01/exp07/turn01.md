```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic
from sympy import Poly, Symbol, ZZ

t = Symbol("t")
start = monotonic()

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    f = Poly.from_list(g[::-1], t, domain=ZZ).sqf_part()
    a, b = f, f.diff()
    seq = [a]
    while not b.is_zero:
        seq.append(b)
        exponent = a.degree() - b.degree() + 1
        r = a.prem(b)
        if b.LC() > 0 or exponent % 2 == 0:
            r = -r
        a, b = b, r.primitive()[1]
    minus_inf = [int(p.LC() > 0) * 2 - 1 for p in seq]
    minus_inf = [s * (-1)**p.degree() for s, p in zip(minus_inf, seq)]
    at_zero = [(1 if p.TC() > 0 else -1 if p.TC() < 0 else 0) for p in seq]
    return f.degree(), variations(minus_inf), variations(at_zero)

def sign_at(g, p, shift):
    # Evaluate at -p * 2**shift, clearing denominators by a positive power of 2.
    v = g[-1]
    if shift >= 0:
        x = -(p << shift)
        for a in reversed(g[:-1]):
            v = v*x + a
    else:
        bits = -shift
        for k, a in enumerate(reversed(g[:-1]), 1):
            v = -p*v + (a << (k*bits))
    return (v > 0) - (v < 0)

def mesh_certificate(g):
    d = len(g) - 1
    lo = min(0, g[0].bit_length() - g[1].bit_length() - 2)
    hi = max(0, g[-2].bit_length() - g[-1].bit_length() + 2)
    for b in range(6):
        D = 1 << b
        signs = [1]
        for e in range(lo, hi + 1):
            signs.extend(sign_at(g, p, e-b) for p in range(D, 2*D))
        signs.append((-1)**d)
        if variations(signs) == d:
            return D, lo, hi
    return None

T = [[], [1]]
c = [0, 1]
certified = 0
total_roots = 0
max_mesh = 0
for n in range(2, 181):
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
    if n == 8:
        assert g == [5040,147518,416724,85680]
    if n < 9:
        continue
    cert = mesh_certificate(g) if all(a > 0 for a in g) else None
    if n <= 20 or cert is None:
        sd, vm, vz = sturm(g)
        if vm-vz != sd:
            print("FIRST FAILURE: N =", n, "g ascending =", g,
                  "squarefree degree =", sd, "V(-inf), V(0) =", (vm,vz), flush=True)
            break
        if n in (9,10,20) or cert is None:
            print("N =", n, "Sturm (squarefree degree,V(-inf),V(0)) =", (sd,vm,vz),
                  "g ascending =" if n <= 10 else "", g if n <= 10 else "", flush=True)
    if cert:
        max_mesh = max(max_mesh, cert[0])
    certified += 1
    total_roots += len(g)-1
    if n % 20 == 0:
        print("through", n, "last mesh (subdivisions/octave,lo,hi) =", cert,
              "elapsed seconds =", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 235:
        break
print("certified consecutive N=9.."+str(8+certified), "cases =", certified,
      "gamma roots with multiplicity =", total_roots, "largest mesh density =", max_mesh)
```
