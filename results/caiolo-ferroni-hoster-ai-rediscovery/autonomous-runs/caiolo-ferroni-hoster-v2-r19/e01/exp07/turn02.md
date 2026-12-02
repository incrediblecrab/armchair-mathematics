```python
from math import comb, gcd
from itertools import accumulate
import sympy as s

y = s.Symbol("y")

def full_rows(m, R):
    W, T = [1], [[1]]
    for r in range(1, R + 1):
        c = 1 + (r-1)*m
        W = [c*a+b for a,b in zip(W+[0], [0]+W)]
        # Theorem 4.1: add W(r,b)*T_b times x through x^(r-b-1).
        diff = [0]*(r+1)
        for b in range(r-1):
            for i, v in enumerate(T[b]):
                w = W[b]*v
                diff[i+1] += w
                diff[i+r-b] -= w
        T.append(list(accumulate(diff))[:r])
        h = T[r].copy()
        for b in range(r):
            for i, v in enumerate(T[b]):
                h[i] += W[b]*v
        assert h == h[::-1] and h[0] == W[0]
        d = r-1
        g = []
        for i in range(d//2+1):
            g.append(h[i]-sum(g[j]*comb(d-2*j, i-j) for j in range(i)))
        yield r, h, g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    d = gcd(*p)
    return [v//d for v in p] if d > 1 else p

def negrem(A, B):
    R = A.copy()
    while len(R) >= len(B):
        a,b = R[-1], B[-1]
        g = gcd(a,b)
        u,v = abs(b)//g, (a//g)*(1 if b > 0 else -1)
        offset = len(R)-len(B)
        R = [u*t for t in R]
        for j,t in enumerate(B):
            R[j+offset] -= v*t
        R = primitive(R)
    return [-t for t in R]

def variations(vals):
    signs = [v > 0 for v in vals if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(g):
    P = s.Poly.from_list(g[::-1], y, domain=s.ZZ)
    Q = P.sqf_part()
    A = primitive(list(map(int, reversed(Q.all_coeffs()))))
    assert A[0] != 0
    B = primitive([i*A[i] for i in range(1,len(A))])
    at_left, at_zero = [], []
    while A:
        at_left.append((-1)**(len(A)-1)*A[-1])
        at_zero.append(A[0])
        if not B:
            break
        A,B = B,negrem(A,B)
    assert len(A) == 1
    return P.degree(), Q.degree(), variations(at_left), variations(at_zero)

orders = list(range(2,25)) + [32,64,100,256,1000,65536,10**6]
tested, repeated = 0, 0
for m in orders:
    R = 48 if m in (2,3,10,100) else 32
    for r,h,g in full_rows(m, R):
        if r < 8:
            continue
        deg, sqdeg, left, zero = sturm(g)
        tested += 1
        repeated += deg != sqdeg
        if left-zero != sqdeg:
            P = s.Poly.from_list(h[::-1], y, domain=s.ZZ)
            print("CANDIDATE full cyclic Dowling", (r,m), "H ascending =", h,
                  "gamma ascending =", g, "square-free gamma Sturm =", (sqdeg,left,zero),
                  "H square-free degree, negative-root count =",
                  (P.sqf_part().degree(), P.sqf_part().count_roots(-s.oo,0)), flush=True)
            raise SystemExit
        if (m,r) in ((2,9),(2,48),(10**6,32)):
            print("r,m =", (r,m), "gamma degree, sqf degree, V(-inf), V(0) =",
                  (deg,sqdeg,left,zero), "gamma ascending =" if r==9 else "",
                  g if r==9 else "", flush=True)
    print("order", m, "passed ranks 8 through", R, flush=True)
print("Total exact square-free Sturm counts:", tested, "; repeated-root gamma cases:", repeated)
```
