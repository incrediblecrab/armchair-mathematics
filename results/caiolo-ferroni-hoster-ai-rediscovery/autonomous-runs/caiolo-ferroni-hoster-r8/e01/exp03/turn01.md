```python
from itertools import product
from functools import cache
import sympy as sp
from sympy.polys.rings import ring

R, q, s = ring("q,s", sp.ZZ)

def gamma(Q, S, delete):
    @cache
    def gaussian(n, k, t):
        if k == 0 or k == n:
            return 1
        return gaussian(n-1, k-1, t) + t**k * gaussian(n-1, k, t)

    types = sorted(product(range(2), range(3), range(4)), key=sum)
    if delete:
        types.remove((1, 0, 0))
    F = {}
    for T in types:
        c, a, b = T
        f = [int(sum(T) == 0), 0, 0]
        h_off = [0, 0, 0]
        for (d, i, j), g in F.items():
            if d > c or i > a or j > b:
                continue
            k = c+a+b-d-i-j
            n = (gaussian(a, i, Q) * gaussian(b, j, S)
                 * Q**((c-d)*i) * S**((c-d)*j))
            w = (-1)**k * n
            for z in range(3):
                # Prop. 4.6: subtract w*(1+x+...+x^k)*F_lower.
                f[z] -= w * sum(g[max(0, z-k):z+1])
                # Prop. 4.7: add w*x^k*F_lower; diagonal added below.
                if z >= k:
                    h_off[z] += w * g[z-k]
        F[T] = f
    h0, h1, h2 = [f[i]+h_off[i] for i in range(3)]
    return h0, h1-5*h0, h2-3*h1+5*h0

def substitute(p, Q, S):
    return sum(int(c)*Q**a*S**b for (a,b), c in p.items())

z = sp.Symbol("z")
for delete in (False, True):
    A, B, C = gamma(q, s, delete)
    D = B*B - 4*A*C
    print("\nCOMMON POINT", "deleted" if delete else "retained")
    print("A,B,C =", [sp.factor(p.as_expr()) for p in (A,B,C)])
    abc22 = tuple(substitute(p, 2, 2) for p in (A,B,C))
    assert abc22 == gamma(2, 2, delete)
    print("q=s=2: gamma, discriminant =", abc22, substitute(D, 2, 2))
    for label, Q, S in [("unshifted", q, s), ("quadrant", 2+q, 2+s),
                        ("q>=s", 2+s+q, 2+s), ("s>=q", 2+q, 2+q+s)]:
        P = substitute(D, Q, S)
        vals = [int(c) for c in P.values()]
        print(label, "nonzero terms, negative terms, min, constant =",
              len(vals), sum(c < 0 for c in vals), min(vals), P.get((0,0),0))
    for Q in (2, 3, 4, 5, 7, 8, 16, 31, 64, 257, 1024):
        P = sp.Poly(substitute(D, Q, z), z)
        boxes = P.intervals(inf=2, eps=sp.Rational(1,100))
        print("q, sign at s=2, root boxes for s>=2 =", Q, sp.sign(P.eval(2)), boxes)
        if boxes:
            print("negative prime-power witnesses:",
                  [(S, gamma(Q,S,delete), P.eval(S)) for S in range(2,2000)
                   if len(sp.factorint(S)) == 1 and P.eval(S) < 0][:3])
```
