```python
from functools import cache
from math import comb
from itertools import product
import sympy as sp

Q = sp.Symbol("Q")
Z = sp.Poly(Q, Q, domain=sp.ZZ)
one, zero = Z**0, 0*Z

def component(n, s):
    @cache
    def gauss(j, i):
        if i < 0 or i > j:
            return 0
        if i == 0 or i == j:
            return 1
        return gauss(j-1, i-1) + s**i * gauss(j-1, i)

    @cache
    def incidence(child, parent):
        i, a = child
        j, b = parent
        if not b:
            return 0 if a else gauss(j, i)
        return gauss(j-1, i-1) if a else s**i * gauss(j-1, i)

    return ([(i, 0) for i in range(n)] +
            [(i, 1) for i in range(2, n+1)]), incidence

def compute(u, v, q):
    A, left = component(u, q)
    B, right = component(v, Z)
    types = [(a, b) for a, b in product(A, B)
             if a[1] == b[1] or a[0] == 0 or b[0] == 0]
    def rank(T):
        (i, a), (j, b) = T
        return i+j-a*b

    top = ((u, 1), (v, 1))
    F = {}
    for T in sorted(types, key=rank):
        r = rank(T)
        if r == 0:
            F[T] = [one]
            continue
        f = [zero]*(r+1)
        if T == top:
            correction = [zero]*(r+1)
        for C, fc in F.items():
            d = r-rank(C)
            if d <= 0:
                continue
            n = left(C[0], T[0])*right(C[1], T[1])
            if not n:
                continue
            signed = (-1)**d * n
            for k, p in enumerate(fc):
                w = signed*p
                for h in range(d+1):
                    f[k+h] -= w
                if T == top:
                    correction[k+d] += w
        assert f == f[::-1]
        F[T] = f

    r = rank(top)
    h = [a+b for a, b in zip(F[top], correction)]
    assert h.pop() == zero and h == h[::-1]
    D = r-1
    rem = h.copy()
    gamma = []
    for j in range(D//2+1):
        p = rem[j]
        gamma.append(p)
        for k in range(D-2*j+1):
            rem[j+k] -= comb(D-2*j, k)*p
    assert all(p == zero for p in rem)
    # Parallel connection has chi1*chi2/(lambda-1); contracting p is a direct sum.
    assert gamma[0] == (q**comb(u,2)*Z**comb(v,2) -
                        q**comb(u-1,2)*Z**comb(v-1,2))
    return h, gamma

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(P):
    # Q^e is strictly positive on the search interval.
    e = P.terms()[-1][0][0]
    a = P.exquo(Z**e).primitive()[1]
    seq = [a]
    if a.degree() > 0:
        b = a.diff().primitive()[1]
        seq.append(b)
        while b.degree() > 0:
            # Positive divisor LC makes prem a positive multiple of the true rem.
            negrem = -a.prem(b if b.LC() > 0 else -b)
            if negrem.is_zero:
                break
            c = negrem.primitive()[1]
            seq.append(c)
            a, b = b, c
    return (e, variations([sp.sign(p.eval(2)) for p in seq]),
            variations([sp.sign(p.LC()) for p in seq]))

for u, v in [(3,5), (4,4), (4,5)]:
    for q in (2,3,8,31):
        H, G = compute(u, v, q)
        a,b,c,d = G
        delta = b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d
        print((u,v,q), "deg(gamma_i)", [p.degree() for p in G],
              "deg(delta)", delta.degree(),
              "Sturm (removed Q exponent,V(2),V(+inf)) delta,d:",
              sturm(delta), sturm(d),
              "signs at 2:", sp.sign(delta.eval(2)), sp.sign(d.eval(2)),
              "all coefficients after Q=2+z strictly positive (a,b,c,d,delta):",
              [all(k > 0 for k in p.shift(2).all_coeffs()) for p in G+[delta]],
              flush=True)
        if q == 2:
            print("  Q=2: Gamma,H (ascending),disc:",
                  [p.eval(2) for p in G], [p.eval(2) for p in H], delta.eval(2))
            print("  leading Q coefficients of Gamma:", [p.LC() for p in G])
        if delta.eval(2) <= 0 or sturm(delta)[1] != sturm(delta)[2] or d.eval(2) <= 0 or sturm(d)[1] != sturm(d)[2]:
            print("  critical intervals:", [(p.intervals(inf=2, eps=sp.Rational(1,1000))) for p in (delta,d)])
```
