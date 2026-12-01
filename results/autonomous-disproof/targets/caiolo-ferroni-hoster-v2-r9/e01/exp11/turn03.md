```python
from math import comb
from time import monotonic
import signal
from sympy import Poly, ZZ, symbols

q, t = symbols("q t")
R = ZZ.poly_ring(q)
Q, one, zero = R.gens[0], R.one, R.zero

def variations(coeffs):
    signs = [1 if int(c) > 0 else -1 for c in coeffs if c]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def timeout(*_):
    raise TimeoutError

row, H, K = [one], [[one]], [None, [one]]
start = monotonic()
signal.signal(signal.SIGALRM, timeout)
signal.alarm(250)
try:
    for r in range(1, 17):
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
        D, g = r-1, []
        for k in range(D//2+1):
            g.append(h[k] - sum((a*comb(D-2*j, k-j) for j,a in enumerate(g)), zero))
        assert all(a and all(c > 0 for c in a.values()) for a in g)
        v = min(i for a in g for (i,) in a)
        f = Poly.from_list([a.exquo(Q**v) for a in reversed(g)], t, domain=R)
        delta = Poly(f.discriminant(), q, domain=ZZ)
        assert not delta.is_zero
        e = min(i for (i,), c in delta.terms())
        residual = delta.exquo(Poly(q**e, q, domain=ZZ)).primitive()[1]
        shifted = residual.shift(2)
        assert shifted.TC() != 0
        v0, v2 = variations(residual.all_coeffs()), variations(shifted.all_coeffs())
        print("r, gamma q-content exponent, normalized discriminant q-exponent, "
              "residual degree, Descartes variations at shifts 0 and 2:",
              r, v, e, residual.degree(), v0, v2, flush=True)
        if r == 5:
            print("rank 5 normalized gamma =", f.as_expr().collect(t),
                  "; primitive residual discriminant =", residual.as_expr(), flush=True)
        if v2:
            boxes = residual.intervals(inf=2)
            print("all discriminant root isolators on [2,infinity):", boxes, flush=True)
            if boxes:
                break
        print("elapsed seconds", round(monotonic()-start, 2), flush=True)
except TimeoutError:
    print("time budget reached during rank", r, flush=True)
finally:
    signal.alarm(0)
```
