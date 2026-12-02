```python
from math import comb
from time import monotonic
from sympy import ZZ, Poly, Symbol
from sympy.polys.euclidtools import dup_discriminant

D = ZZ.poly_ring("q")
q = D.gens[0]
one, zero = D.one, D.zero
Q = Symbol("q")
H, K, row = [[one]], [None, [one]], [one]
start = monotonic()

def variations(values):
    signs = [1 if c > 0 else -1 for c in values if c]
    return sum(a != b for a, b in zip(signs, signs[1:]))

for r in range(1, 15):
    row = [one] + [row[d-1] + q**d * row[d] for d in range(1, r)] + [one]
    if r > 1:
        k = K[-1]
        K.append([a+b for a,b in zip([-c for c in k]+[zero],
                                      [zero]+[q**(r-1)*c for c in k])])
    h = [zero]*r
    for d in range(1, r+1):
        for i, c in enumerate(K[d]):
            w = row[d]*c
            for j, v in enumerate(H[r-d]):
                h[i+j] = h[i+j] + w*v
    H.append(h)
    assert h == h[::-1] and h[0] == q**comb(r, 2)
    n = r-1
    gamma = []
    for j in range(n//2+1):
        gamma.append(h[j] - sum((comb(n-2*i,j-i)*gamma[i] for i in range(j)), zero))
    assert all(c and all(v > 0 for v in c.values()) for c in gamma)
    if len(gamma) < 3:
        print("r", r, "constant/linear gamma, positive coefficients for all q>0", flush=True)
        continue

    e = min(a for c in gamma for (a,) in c)
    g = [D.exquo(c, q**e) for c in gamma]
    delta = dup_discriminant(g[::-1], D)
    assert delta
    v = min(a for (a,) in delta)
    delta = D.exquo(delta, q**v)
    p = Poly.from_dict({a:int(c) for a,c in delta.items()}, Q, domain=ZZ)
    v0 = variations(p.all_coeffs())
    v2 = 0 if v0 == 0 else variations(p.shift(2).all_coeffs())
    print("r", r, "gamma degree", len(g)-1, "common q exponent", e,
          "discriminant q exponent", v, "remaining degree", p.degree(),
          "Descartes variations at 0,2", (v0,v2),
          "sign at 2", int(p.eval(2)>0)-int(p.eval(2)<0),
          "elapsed", round(monotonic()-start,1), flush=True)
    if r in (5,6):
        print("reduced discriminant ascending:", list(reversed(p.all_coeffs())), flush=True)
    if v2:
        print("discriminant root isolators on [2,infinity):", p.intervals(inf=2), flush=True)
    if monotonic()-start > 140:
        break
```
