```python
from functools import cache
from itertools import permutations, combinations
from math import comb
import sympy as sp

q, z = sp.symbols("q z")
Q = sp.Poly(q, q, domain=sp.ZZ)
one, zero = Q**0, 0*Q

@cache
def gaussian(s, b):
    if b == 0 or b == s:
        return one
    return gaussian(s-1, b-1) + Q**b * gaussian(s-1, b)

def dual_chow(a):
    n = Q**2 + one
    h = {(a, 2): [one]}
    for i in range(a, -1, -1):
        for j in range(2, -1, -1):
            D = a+2-i-j
            if D == 0:
                continue
            row = [zero]*D + [(-1)**D * one]
            for I in range(i, a+1):
                for J in range(j, 3):
                    d = I+J-i-j
                    if not d:
                        continue
                    N = gaussian(a-i, I-i) * (n if (j,J) == (0,1) else one)
                    for e, c in enumerate(h[I,J]):
                        term = (-1)**(d+1) * N * c
                        for b in range(d+1):
                            row[e+b] += term
            assert row[-1].is_zero and row[:-1] == row[-2::-1]
            h[i,j] = row[:-1]
    return h[0,0]

def determinant(H, indices):
    ans = 0
    for p in permutations(indices):
        inversions = sum(b > c for i,b in enumerate(p) for c in p[i+1:])
        v = (-1)**inversions
        for i,j in zip(indices, p):
            v *= H[i][j]
        ans += v
    return ans

def primitive_without_q(p):
    valuation = min(e[0] for e in p.monoms())
    content, f = p.exquo(Q**valuation).primitive()
    return valuation, content, f

def experiment(a):
    h = dual_chow(a)
    m = (a+1)//2
    g = []
    for j in range(m+1):
        g.append(h[j] - sum(g[s]*comb(2*m-2*s,j-s) for s in range(j)))
    A = g[0]
    assert A == Q**(comb(a,2)+2)
    print("a =", a, "R coefficients in descending z order: (q-degree, leading coefficient)",
          [(c.degree(),c.LC()) for c in g], flush=True)

    # Work with the roots of A^m R(z/A)/A, so Newton sums are in ZZ[q].
    c = [one] + [g[i]*A**(i-1) for i in range(1,m+1)]
    s = [m*one]
    for k in range(1,2*m-1):
        s.append(-sum((c[j]*s[k-j] for j in range(1,min(k-1,m)+1)), zero)
                 - (k*c[k] if k <= m else zero))
    H = [[s[i+j] for j in range(m)] for i in range(m)]
    minors = [determinant(H,tuple(range(t))) for t in range(1,m+1)]
    disc = minors[-1].exquo(A**((m-1)*(m-2)))
    assert all(not p.is_zero for p in minors)
    stripped = [primitive_without_q(p) for p in minors]
    B = 0
    while not all(all(v*f.LC() >= 0 for v in f.shift(B).all_coeffs())
                  and f.shift(B).TC()*f.LC() > 0 for _,_,f in stripped):
        B = 2 if not B else 2*B
    print("Uniform tail starts at q =", B,
          "; leading minor certificates: (q-valuation, content, residual degree,"
          " min and max coefficients after shift, unshifted LC)")
    for v, content, f in stripped:
        coeff = f.shift(B).all_coeffs()
        print((v, content, f.degree(), min(coeff), max(coeff), f.LC()))

    b = 2
    while b <= max(2,B):
        gc = [c.eval(b) for c in g]
        R = sp.Poly.from_list(gc, z, domain=sp.ZZ)
        assert disc.eval(b) == R.discriminant()
        raw = [sp.Rational(p.eval(b),gc[0]**(t*(t-1)))
               for t,p in enumerate(minors,1)]
        if b == 2 or not all(v > 0 for v in raw):
            print("q,n =", (b,b*b+1), "H* ascending =", [c.eval(b) for c in h],
                  "R descending =", gc, "Hermite leading minors =", raw,
                  "R discriminant =", R.discriminant(),
                  "distinct negative R roots =", R.count_roots(-sp.oo,0), flush=True)
        if any(v < 0 for v in raw):
            print("COUNTEREXAMPLE a,q,n =", (a,b,b*b+1))
            for t,v in enumerate(raw,1):
                if v < 0:
                    print("Negative principal minor on indices",tuple(range(t)), "=", v)
                    break
            return
        if not all(v > 0 for v in raw):
            Hb = [[sp.Rational(H[i][j].eval(b), gc[0]**(i+j))
                   for j in range(m)] for i in range(m)]
            for t in range(1,m+1):
                for J in combinations(range(m),t):
                    v = determinant(Hb,J)
                    if v < 0:
                        print("COUNTEREXAMPLE a,q,n =", (a,b,b*b+1),
                              "negative principal minor",J,v)
                        return
        b *= 2
    print("All requested powers of two certified;",
          "tail leading-minor signs =", [sp.sign(f.LC()) for _,_,f in stripped],
          flush=True)

for a in (7,5):
    experiment(a)
```
