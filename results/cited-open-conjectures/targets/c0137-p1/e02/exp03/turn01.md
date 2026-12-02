```python
from collections import defaultdict
from functools import cache
from math import gcd
import sympy as sp

t = sp.symbols("t")
T = sp.Poly(t, t, domain=sp.ZZ)
one = T**0
rs = list(sp.primerange(59, 128))
ms = (55, 85, 187, 385)

@cache
def phi(n):
    return sp.Poly.from_list(sp.cyclotomic_poly(n, t, polys=True).all_coeffs(),
                             t, domain=sp.ZZ)

def sections(f):
    a = f.all_coeffs()[::-1]
    return tuple(sp.Poly.from_list(a[j::3][::-1], t, domain=sp.ZZ)
                 for j in range(3))

def strip(S, delta):
    # Lemma 3.1: gcd(S,t**delta-1) is a product of distinct Phi_d.
    v = gcd(int(S.eval(2)), (1 << delta) - 1)
    orders, product = [], one
    for d in sp.divisors(delta):
        c = phi(d)
        if v % int(c.eval(2)) == 0 and S.rem(c).is_zero:
            orders.append(d)
            product *= c
    return tuple(orders), S.exquo(product)

def label(h):
    if h.degree() <= 8:
        return str(h.as_expr())
    return f"deg={h.degree()}, LC={h.LC()}, TC={h.TC()}, h(2)={h.eval(2)}"

fixed = {}
hits = []
for m in ms:
    f = phi(m)
    A, B, C = sections(f)
    K = B**3 - T*C**3
    fixed[m] = (A, B, C, K)
    fiber_groups, strip_groups = defaultdict(list), defaultdict(list)
    for r in rs:
        S = phi(9*r) + f
        delta = abs(phi(9*r).degree() - f.degree())
        assert delta > 0 and S.LC() == 1
        orders, R = strip(S, delta)
        strip_groups[orders].append(r)
        H = (A + phi(3*r))*C - B**2
        G = K.gcd(H)
        desc = []
        for h, e in G.factor_list()[1]:
            if (T*C).rem(h).is_zero:
                kind = "excluded: divides yC"
            elif h.is_cyclotomic:
                kind = "cyclotomic"
            else:
                kind = "non-torsion two-root fiber"
                D = R.gcd(h.compose(T**3))
                Q = R.exquo(D)
                assert D.degree() == 2*h.degree() and Q.degree() > 0
                assert D.LC() == 1 and D*Q == R and R.TC() == 2
                hits.append((9*r, m))
                print("CERTIFICATE (n,m) =", (9*r,m), "strip orders =", orders,
                      "h(y) =", h.as_expr(), "D(x) =", D.as_expr(),
                      "(R/D)(x) =", Q.as_expr(), flush=True)
            desc.append((label(h), e, kind))
        fiber_groups[tuple(desc)].append(r)
        if (r,m) == (59,55):
            print("SEED (531,55): delta =", delta, "strip orders =", orders,
                  "deg R =", R.degree(), "fiber gcd =", G.as_expr(), flush=True)
    print("m =", m, "deg K =", K.degree(), flush=True)
    for factors, primes in fiber_groups.items():
        print("  exact fiber gcd factors:", factors or "1", "at r =", primes)
    for orders, primes in strip_groups.items():
        print("  stripped orders:", orders or "none", "at r =", primes)
    print(flush=True)

print("Grid complete:", len(ms)*len(rs), "pairs; hits =", hits, flush=True)
for m, (A, B, C, K) in fixed.items():
    rad = K.sqf_part()
    eligible = rad.exquo(rad.gcd(T*C))
    fs = eligible.factor_list()[1]
    print("Fixed m =", m, "after removing repeated factors and factors of yC:",
          [(label(h), "torsion" if h.is_cyclotomic else
            "nonintegral" if h.LC() != 1 else "non-torsion integral candidate")
           for h, e in fs], flush=True)
```
