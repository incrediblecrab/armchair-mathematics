```python
from fractions import Fraction as F
from math import prod

def enumerate_actions(m):
    n = 2**m
    planes = [(a, b, a ^ b) for a in range(1, n)
              for b in range(a + 1, n) if b < (a ^ b)]

    def linear_maps(images):
        if len(images) == n:
            yield images
            return
        for v in range(1, n):
            if v not in images:
                yield from linear_maps(images + tuple(x ^ v for x in images))

    order = points = planes_deranged = 0
    for g in linear_maps((0,)):
        order += 1
        points += not any(g[x] == x for x in range(1, n))
        planes_deranged += not any(g[a] in W and g[b] in W
                                   for W in planes for a, b in [W[:2]])
    return order, points, planes_deranged

def mobius_coefficients(q, n):
    a = [F(1)]
    for j in range(1, n + 1):
        a.append(-a[-1] / (q**j - 1))
    return a

N = 64
a = mobius_coefficients(2, N)
b = mobius_coefficients(4, N // 2)
v = [sum(a[:m+1]) for m in range(N+1)]
s = [v[m] + (v[m-1] if m else 0) for m in range(N+1)]
w = [sum(b[j] * s[m-2*j] for j in range(m//2+1)) for m in range(N+1)]

for m in (3, 4):
    order, d1, d2 = enumerate_actions(m)
    assert order == prod(2**m - 2**i for i in range(m))
    assert (F(d1, order), F(d2, order)) == (v[m], w[m])
    print("exhaustive m, |G|, D1, D2:", m, order, d1, d2)

for m in range(3, 9):
    print("m, point fraction, plane fraction:", m, v[m], w[m])

for label, vals, start in [("points", v, 3), ("planes", w, 3),
                           ("planes excluding dual points", w, 4)]:
    value, m = min((vals[m], m) for m in range(start, N+1))
    order = prod(2**m - 2**i for i in range(m))
    d = value * order
    assert d.denominator == 1
    print(label, "minimum through", N, ": m, delta, D, 325D-89|G|:",
          m, value, d, 325*d-89*order)

# For m >= 8, s_m >= 2v_5, s_(m-2) <= 2v_4, s_(m-4) >= 2v_3.
# Every s_t for t >= 0 lies in [1/3, 1], so successive absolute
# convolution terms decrease; truncating after j=3 gives a lower bound.
tail_floor = 2*v[5] + b[1]*2*v[4] + b[2]*2*v[3] + b[3]
assert all(w[m] >= tail_floor for m in range(8, N+1))
assert tail_floor > w[6] > F(89, 325)
print("all-m plane floor for m >= 8:", tail_floor)
print("point minimum minus threshold:", v[3] - F(89, 325))
```
