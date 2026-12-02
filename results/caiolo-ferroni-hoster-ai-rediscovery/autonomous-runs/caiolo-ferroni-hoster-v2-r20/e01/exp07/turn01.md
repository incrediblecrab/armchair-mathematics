```python
from itertools import accumulate
from math import comb, factorial
from fractions import Fraction
from time import monotonic

def gamma_rows(N):
    c = [0, 1]
    T = [None, [1]]
    for n in range(2, N + 1):
        c = [0] + [c[b-1] + (n-1)*c[b] for b in range(1, n)] + [1]
        delta = [0]*n
        h = [0]*(n-1)
        for b in range(1, n):
            d = n-b
            for j, v in enumerate(T[b]):
                w = c[b]*v
                h[j] += w
                if d >= 2:
                    delta[j+1] += w
                    delta[j+d] -= w
        t = list(accumulate(delta))[:n-1]
        T.append(t)
        h = [v+w for v, w in zip(h, t)]
        assert h == h[::-1] and h[0] == factorial(n-1)
        D = n-2
        g = []
        for j in range(D//2+1):
            g.append(h[j] - sum(v*comb(D-2*i, j-i) for i, v in enumerate(g)))
        yield n, g

def dyadic_sign(g, m, k):
    # Sign of G(-m/2^k), clearing the positive denominator.
    a = g[-1]
    shift = 0
    for v in reversed(g[:-1]):
        shift += k
        a = (v << shift) - m*a
    return (a > 0) - (a < 0)

def bracket(g):
    d = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    for s in (0, 2, 4, 6):
        sign = 1
        witnesses = [(0, 0)]
        for e in range(min(exps)-2, max(exps)+3):
            k = max(s-e, 0)
            for u in range(1 << s, 2 << s):
                m = u << max(e-s, 0)
                v = dyadic_sign(g, m, k)
                if v and v != sign:
                    witnesses.append((m,k))
                    sign = v
                    if len(witnesses) == d+1:
                        return s, witnesses
    return None

def sturm_fallback(g):
    from sympy import Poly, symbols, ZZ
    z = symbols("z")
    p = Poly.from_list(g[::-1], z, domain=ZZ)
    q = p.sqf_part()
    a, b = q, q.diff()
    seq = [a, b]
    while b.degree() > 0:
        k = a.degree()-b.degree()+1
        r = a.prem(b)
        if b.LC() > 0 or k % 2 == 0:
            r = -r
        r = r.primitive()[1]
        assert not r.is_zero
        seq.append(r)
        a, b = b, r
    def changes(values):
        signs = [v > 0 for v in values if v != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return q.degree(), changes([p.LC()*(-1)**p.degree() for p in seq]), changes([p.TC() for p in seq])

start = monotonic()
last = 8
total = 0
for n, g in gamma_rows(144):
    if n < 9:
        continue
    assert min(g) > 0
    cert = bracket(g)
    if cert is None:
        deg, left, right = sturm_fallback(g)
        print("Sturm:", n, "squarefree degree", deg, "V(-inf),V(0)", left, right, flush=True)
        if left-right < deg:
            print("COUNTEREXAMPLE n =", n, "G ascending =", g, flush=True)
            break
        count = left-right
    else:
        s, witnesses = cert
        count = len(witnesses)-1
        if n == 9:
            print("n=9 G ascending:", g, "alternating-sign points:",
                  [str(Fraction(-m,1 << k)) for m,k in witnesses], flush=True)
    total += count
    last = n
    if n % 24 == 0:
        print("certified through", n, "last degree", len(g)-1, "seconds", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 240:
        break
print("Certified contiguous range: 9 through", last, "; total distinct negative gamma roots across rows:", total)
```
