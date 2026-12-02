```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod
import sympy as sp
from sympy.polys.rings import ring

top = (4, (0, 0, 0))
bottom = (0, (0, 0, 0))

def rank(A):
    return 2*A[0] + sum(A[1])

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def compute(q, check_binary=False):
    @cache
    def G(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return G(n-1, k-1) + q**k * G(n-1, k)

    @cache
    def gl(h):
        return prod(q**h - q**i for i in range(h))

    @cache
    def traces(n):
        out = {}
        for a, b, c in product(range(n+1), repeat=3):
            if max(a+b, a+c, b+c) > n:
                continue
            first_two = G(n,a) * G(n-a,b) * q**(a*b)
            third = sum(G(a,h)*G(b,h)*gl(h)*G(n-a-b,c-h)
                        * q**((a+b-h)*(c-h))
                        for h in range(min(a,b,c)+1))
            out[a,b,c] = first_two * third
        return out

    if check_binary:
        for n in range(5):
            seen, todo = {1}, [1]
            while todo:
                U = todo.pop()
                for v in range(1 << n):
                    if U & (1 << v):
                        continue
                    V = U | sum(1 << (w^v) for w in range(1 << n)
                                if U & (1 << w))
                    if V not in seen:
                        seen.add(V)
                        todo.append(V)
            dims = {U: U.bit_count().bit_length()-1 for U in seen}
            brute = Counter((dims[A],dims[B],dims[C])
                            for A in seen for B in seen if A&B == 1
                            for C in seen if A&C == 1 and B&C == 1)
            assert dict(brute) == traces(n)

    @cache
    def down(A):
        t, u = A
        row = {}
        for s in range(t+1):
            n = t-s
            for k, count in traces(n).items():
                base = G(t,s) * count
                for b in product(*(range(ui+1) for ui in u)):
                    v = tuple(sorted(ki+bi for ki,bi in zip(k,b)))
                    lifts = prod(G(ui,bi)*q**((n-ki)*bi)
                                 for ui,ki,bi in zip(u,k,b))
                    B = (s,v)
                    row[B] = row.get(B,0) + base*lifts
        assert row[A] == 1
        return row

    # Propositions 4.6 and 4.7: invert the rank-gap kernel for F*,
    # then convolve with (-x)^gap to recover H*, not the augmented polynomial.
    @cache
    def F(A):
        if A == bottom:
            return (1,)
        r = rank(A)
        coeff = [0]*(r+1)
        for B, m in down(A).items():
            if B == A:
                continue
            gap = r-rank(B)
            assert gap > 0
            for j, f in enumerate(F(B)):
                w = (-1)**(gap+1)*m*f
                for i in range(j,j+gap+1):
                    coeff[i] += w
        return tuple(coeff)

    H = [0]*9
    for B, m in down(top).items():
        gap = 8-rank(B)
        for j, f in enumerate(F(B)):
            H[j+gap] += (-1)**gap*m*f
    assert H.pop() == 0 and H == H[::-1]
    gamma = []
    for j in range(4):
        gamma.append(H[j] - sum(gamma[i]*comb(7-2*i,j-i) for i in range(j)))
    if check_binary:
        print("q=2 flat counts by rank:",
              [sum(m for B,m in down(top).items() if rank(B)==r) for r in range(9)])
        print("q=2 H*, ascending:", H)
    return gamma

samples = {}
for q in (2,3,4,5,7,8,9,16,64):
    g = compute(q, check_binary=(q==2))
    D = disc(g)
    samples[q] = g
    print("q =", q, "gamma =", g, "discriminant =", D, flush=True)
    if D < 0:
        break
else:
    R, Q = ring("q", sp.ZZ)
    z = sp.Symbol("q")
    gs = [sp.Poly(R(v).as_expr(),z) for v in compute(Q)]
    for q, expected in samples.items():
        assert [p.eval(q) for p in gs] == expected
    common = gs[0]
    for p in gs[1:]:
        common = sp.gcd(common,p)
    reduced = [p.exquo(common) for p in gs]
    print("common gamma factor:", sp.factor(common.as_expr()))
    for i,p in enumerate(reduced):
        print("reduced gamma", i, "=", sp.factor(p.as_expr()))
    D = disc(reduced)
    shifted = D.shift(2)
    cc = shifted.all_coeffs()
    print("reduced discriminant at q=2:", D.eval(2))
    print("disc(2+y): degree, leading, constant, min coefficient, #negative, #zero =",
          shifted.degree(), cc[0], cc[-1], min(cc),
          sum(1 for v in cc if v<0), cc.count(0))
    if min(cc) < 0:
        print("discriminant real-root isolators on [2,infinity):",
              D.intervals(eps=sp.Rational(1,100),inf=2))
```
