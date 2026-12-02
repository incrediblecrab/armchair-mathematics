```python
from math import comb
from time import monotonic
import signal
from sympy import Poly, ZZ, symbols

q, t = symbols("q t")
R = ZZ.poly_ring(q)
Q = R.gens[0]
one, zero = R.one, R.zero

def deadline(*_):
    raise TimeoutError

signal.signal(signal.SIGALRM, deadline)
signal.alarm(250)
start = monotonic()
row, H, K = [one], [[one]], [None, [one]]

try:
    for r in range(1, 15):
        row = [one] + [row[d-1] + Q**d * row[d] for d in range(1, r)] + [one]
        if r > 1:
            a = K[-1]
            K.append([u-v for u,v in zip([zero]+[Q**(r-1)*c for c in a], a+[zero])])
        h = [zero]*r
        for d in range(1, r+1):
            for i, a in enumerate(K[d]):
                c = row[d]*a
                for j, b in enumerate(H[r-d]):
                    h[i+j] = h[i+j] + c*b
        H.append(h)
        assert h == h[::-1] and h[0] == Q**comb(r, 2)
        if r < 5:
            continue

        D = r-1
        g = []
        for k in range(D//2+1):
            g.append(h[k] - sum((a*comb(D-2*j, k-j) for j,a in enumerate(g)), zero))
        assert all(a and all(c > 0 for c in a.values()) for a in g)

        # Remove a nonvanishing common factor before taking the discriminant.
        v = min(i for a in g for (i,) in a)
        f = Poly.from_list([a.exquo(Q**v) for a in reversed(g)], t, domain=R)
        delta = Poly(f.discriminant(), q, domain=ZZ)
        assert not delta.is_zero
        e = min(i for (i,), c in delta.terms())
        residual = delta.exquo(Poly(q**e, q, domain=ZZ)).primitive()[1]
        shifted = residual.shift(2)
        coeff = shifted.all_coeffs()
        variations = sum(a*b < 0 for a,b in zip([z for z in coeff if z],
                                                 [z for z in coeff if z][1:]))
        assert shifted.TC() != 0
        print("r, gamma q-content exponent, discriminant q-exponent after normalization,"
              " residual degree, shifted sign variations, residual sign at 2:",
              r, v, e, residual.degree(), variations, int(shifted.TC() > 0), flush=True)
        if r == 5:
            print("rank 5 normalized gamma =", f.as_expr().collect(t),
                  "; primitive residual discriminant =", residual.as_expr(), flush=True)
        if variations:
            print("discriminant isolators on [2,inf):", residual.intervals(inf=2), flush=True)
        print("elapsed seconds", round(monotonic()-start, 2), flush=True)
except TimeoutError:
    print("time budget reached at r =", r, flush=True)
finally:
    signal.alarm(0)
```
