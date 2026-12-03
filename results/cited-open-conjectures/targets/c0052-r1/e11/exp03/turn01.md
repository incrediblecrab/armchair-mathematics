```python
from math import comb
from fractions import Fraction
from collections import Counter

# Independent small-case check: [u^r] X(Y^2+Z^2), with z specialized to 1.
def forest_row(r, i, d):
    def mul(A, B):
        C = Counter()
        for (x, y), a in A.items():
            for (v, w), b in B.items():
                C[x+v, y+w] += a*b
        return C
    X, Y, Z = [[Counter({e: 1})] for e in ((1, 0), (0, 1), (0, 0))]
    for n in range(1, r+1):
        for A, B, C in ((X, Y, Z), (Y, X, Z), (Z, X, Y)):
            A.append(sum((mul(B[h], C[n-1-h]) for h in range(n)), Counter()))
    row = [0]*(d+1)
    for a in range(r+1):
        for b in range(r-a+1):
            c = r-a-b
            for (x, y), v in mul(X[a], mul(Y[b], Y[c]) + mul(Z[b], Z[c])).items():
                if x//2 == i:
                    row[y//2] += v
    return row

def experiment(m):
    r = (1 << (m*m)) + 1
    D, d = 2*m+2, 2*m+1
    k, n = D-1, r+1-D
    i = (r+2)//2-d
    # w=uX=ux+u^2 YZ. In w, Y+Z=(y+z)/(1-w), Y-Z=(y-z)/(1+w).
    # Lagrange extraction leaves [w^n](YZ)^k (w(Y^2+Z^2))'.
    C = [0] + [comb(n+u-1, u-1) for u in range(1, 2*D+2)]
    def pole(p, q):
        # [w^n](1-w)^(-p)(1+w)^(-q), by partial fractions; n is even.
        num = sum((comb(p+q-u-1, p-u)*C[u]) << u for u in range(1, p+1))
        num += sum((comb(p+q-u-1, q-u)*C[u]) << u for u in range(1, q+1))
        v, rem = divmod(num, 1 << (p+q))
        assert not rem
        return v
    H = [comb(n+2*D, 2*D) + comb(n+2*D-1, 2*D)]
    H.extend((-1)**h * comb(k, h)*pole(2*D+1-2*h, 2*h-1)
             for h in range(1, k+1))
    # H[h] multiplies S^(D-h)T^h - S^h T^(D-h), S=(y+z)^2,T=(y-z)^2.
    # At (y,z)=(i sin(theta),cos(theta)) these differences are pure sines.
    tail = sum(map(abs, H[1:]))
    g = []
    for j in range(m+1):
        l = 2*j+1
        num = 0
        for h, v in enumerate(H):
            K = sum((-1)**s*comb(h, s)*comb(D-h, l-s)
                    for s in range(max(0, l-D+h), min(l, h)+1))
            num += v*K
        gj, rem = divmod((num << l)*comb(n, k-1), k*4**k)
        assert not rem and gj > 0
        g.append(gj)
    h = m//2
    R = Fraction((h*g[h])**2, (h+1)**2*g[h-1]*g[h+1])
    target = Fraction((m+3)**2, (m+1)**2)
    assert H[0]*D == (r+1)*comb(n+2*D-1, 2*D-1)
    assert tail <= (2**k-1)*comb(n+2*D-1, 2*D-1)
    if m == 2:
        row = [sum(g[j]*comb(d-2*j, b-j) for j in range(min(b, d-b, m)+1))
               for b in range(d+1)]
        assert row == forest_row(r, i, d)
        print("m=2: i, row, gamma, central R, sine tail/leading:",
              i, row, g, R, Fraction(tail,H[0]), flush=True)
    print("m, floor(10^9 R), sign(R-target), floor(r^2*(R-target)), "
          "alternating-extrema certificate:", m, (10**9*R)//1,
          (R>target)-(R<target), (r*r*(R-target))//1, tail < H[0], flush=True)

print("m=0 if admitted:", forest_row(2, 1, 1), flush=True)
for m in (2, 4, 6, 8, 10, 12, 16, 20, 24):
    experiment(m)
```
