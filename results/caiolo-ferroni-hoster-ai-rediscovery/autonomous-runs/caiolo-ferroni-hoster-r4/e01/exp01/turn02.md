```python
from math import comb
from sympy import ZZ, Poly, symbols, oo
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
one, zero = R.one, R.zero

def signed_inverse(z):
    inv = []
    for j, row in enumerate(z):
        inv.append([-sum((row[k]*inv[k][i] for k in range(i, j)), zero)
                    for i in range(j)] + [one])
    return [[(-1)**(j-i)*a for i, a in enumerate(row)]
            for j, row in enumerate(inv)]

def gamma(p, s, base):
    # q = 2+u, n = base+2v; the factor 2 clears binomial denominators.
    q, n = 2+u, base+2*v
    z = [[one]]
    for j in range(1, p+1):
        row = z[-1]
        z.append([one] + [row[i-1]+q**i*row[i] for i in range(1, j)] + [one])
    A = signed_inverse(z)
    z = [[R(comb(j, i)) for i in range(j+1)] for j in range(s)]
    top = [one, n]
    if s == 3:
        top.append(comb(base, 2)+(2*base-1)*v+2*v**2)
    B = signed_inverse(z+[top+[one]])
    H = {(0, 0): [one]}
    for j in range(p+1):
        for l in range(s+1):
            if j+l == 0:
                continue
            h = [A[j][0]*B[l][0]] + [zero]*(j+l-1)
            for i in range(j+1):
                for k in range(l+1):
                    d = j+l-i-k
                    if d < 2:
                        continue
                    w = A[j][i]*B[l][k]
                    for e, val in enumerate(H[i, k]):
                        term = w*val
                        for shift in range(1, d):
                            h[e+shift] = h[e+shift]+term
            H[j, l] = h
    h, D = H[p, s][:], p+s-1
    g = []
    for k in range(D//2+1):
        a = h[k]
        g.append(a)
        for i in range(D-2*k+1):
            h[i+k] = h[i+k]-comb(D-2*k, i)*a
    assert not any(h)
    return g

def discriminant(g):
    if len(g) == 5:
        e, d, c, b, a = g
        I = 12*a*e-3*b*d+c**2
        J = 72*a*c*e+9*b*c*d-27*a*d**2-27*b**2*e-2*c**3
        return (4*I**3-J**2).exquo(R(27))
    d, c, b, a = g
    return b**2*c**2-4*a*c**3-4*b**3*d-27*a**2*d**2+18*a*b*c*d

def check(p, s, base):
    g = gamma(p, s, base)
    delta = discriminant(g)
    const = lambda f: int(f.get((0, 0), 0))
    t = symbols("t")
    P = Poly.from_list([const(f) for f in reversed(g)], t)
    assert P.discriminant() == const(delta)
    count = P.count_roots(-oo, 0)
    print("PG dimension, s, base n:", p-1, s, base,
          "gamma at q=2,n=base:", [const(f) for f in g],
          "distinct negative roots:", count, flush=True)
    ok = count == len(g)-1
    for name, f in [("constant gamma", g[0]), ("leading gamma", g[-1]),
                    ("discriminant", delta)]:
        neg = [(i, j) for (i, j), c in f.items() if c < 0]
        print(name, "bidegree", tuple(max(m[i] for m in f) for i in (0, 1)),
              "nonzero coefficients", len(f), "negative coefficients", len(neg),
              "constant term", const(f), "first negative indices", neg[:3], flush=True)
        ok = ok and not neg and const(f) > 0
    print("entire real quadrant certified:", ok, flush=True)
    return ok

for p, s in [(7, 2), (4, 3)]:
    if not check(p, s, s):
        check(p, s, s+1)
```
