```python
from math import comb
from functools import cache
import sympy as sp

n = sp.Symbol("n")

def gamma_rows(r, q):
    # G(t) = sum_s binom(n,s) sum_k rows[s][k] t^k.
    d = r - 1
    @cache
    def gauss(j, i):
        if i == 0 or i == j:
            return 1
        return gauss(j-1, i-1) + q**i * gauss(j-1, i)

    def add_product(out, f, length, weight):
        for i, a in enumerate(f):
            for h in range(length):
                out[i+h] += weight*a

    @cache
    def augmented(j, s):
        if j+s == 0:
            return (1,)
        f = [0]*(j+s+1)
        for i in range(j+1):
            for h in range(s+1):
                gap = j+s-i-h
                if gap:
                    w = (-1)**(gap+1)*gauss(j,i)*comb(s,h)
                    add_product(f, augmented(i,h), gap+1, w)
        return tuple(f)

    rows = []
    for s in range(r):
        H = [0]*r
        for j in range(r-s):
            gap = r-j-s
            # At the top, Prop. 4.7 cancels the last power in Prop. 4.6.
            add_product(H, augmented(j,s), gap, (-1)**(gap+1)*gauss(r,j))
        row = []
        for k in range(d//2+1):
            a = H[k]
            row.append(a)
            for i in range(d-2*k+1):
                H[k+i] -= a*comb(d-2*k,i)
        assert not any(H)
        rows.append(row)
    assert rows[0][0] == q**comb(r,2)
    return rows

def n_polynomials(rows):
    P = lambda v: sp.Poly(v, n, domain=sp.QQ)
    basis = [P(1)]
    for s in range(1,len(rows)):
        basis.append((basis[-1]*P(n-s+1)).mul_ground(sp.Rational(1,s)))
    return [sum((b.mul_ground(v) for b,v in zip(basis,col)),P(0))
            for col in zip(*rows)]

def discriminant(a,b,c,d):  # ascending t coefficients
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def nonnegative_roots(p):
    cs = p.all_coeffs()
    if cs[-1] > 0 and min(cs) >= 0:
        return []  # Descartes, and zero is not a root.
    return p.intervals(inf=0, eps=sp.Rational(1,8))

for r in (7,8):
    for q in (2,3,4,5,8,16,31,64):
        rows = gamma_rows(r,q)
        polys = n_polynomials(rows)
        D = discriminant(*polys)
        assert D.degree() <= 4*(r-1)
        print("r,q",r,q,"degree(D)",D.degree(),
              "nonpositive power coefficients [g0,g1,g2,g3,D]",
              [sum(1 for c in p.all_coeffs() if c <= 0) for p in [*polys,D]],
              "nonnegative roots (g3,D)",[nonnegative_roots(p) for p in (polys[3],D)],
              "signs at zero",[sp.sign(p.eval(0)) for p in [*polys,D]],flush=True)
        if q == 2:
            print("  G at n=1:",[p.eval(1) for p in polys],
                  "disc at n=1:",D.eval(1),
                  "coefficient of binom(n,r-1):",rows[-1],flush=True)
```
