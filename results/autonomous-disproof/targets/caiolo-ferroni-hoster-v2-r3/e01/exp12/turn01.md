```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import sympy as sp

x = sp.Symbol("x")

@cache
def A(n, t, m):
    # Distribute n labels among t named boxes and m nonempty unnamed boxes.
    if m < 0 or m > n:
        return 0
    if n == 0:
        return 1
    return (t + m) * A(n - 1, t, m) + A(n - 1, t, m - 1)

@cache
def blocks(u, v, k):
    # Coefficients u!v!k! [U^u V^v W^k] B^h/h!, indexed by h.
    # Of the h blocks, t contain universals; m others must meet both colors.
    if u > v:
        return blocks(v, u, k)
    counts = [0] * (k + u + 1)
    for t in range(k + 1):
        ways = A(k, 0, t)
        if ways:
            for m in range(u + 1):
                counts[t + m] += (ways * factorial(m)
                                  * A(u, t, m) * A(v, t, m))
    return tuple((h, c) for h, c in enumerate(counts) if c)

@cache
def H(i, j, k):
    if i > j:
        return H(j, i, k)
    n = i + j + k
    if n == 1:
        return (1,)
    # W H = Y, W_d=(-1)^d (1+...+x^d), Y_d=(-x)^d.
    # Accumulate (1-x) H so each interval weight needs just two shifts.
    diff = [0] * (n + 1)
    diff[n - 1] = (-1)**(n - 1)
    diff[n] = -diff[n - 1]
    for p in range(i + 1):
        for q in range(j + 1):
            choose = comb(i, p) * comb(j, q)
            for h, c in blocks(i - p, j - q, k):
                d = n - p - q - h
                if d == 0:
                    assert (p, q, h, c) == (i, j, k, 1)
                    continue
                weight = choose * c * (1 if d % 2 else -1)
                for e, v in enumerate(H(p, q, h)):
                    term = weight * v
                    diff[e] += term
                    diff[e + d + 1] -= term
    result = tuple(accumulate(diff))
    assert result[-2:] == (0, 0)
    P = result[:-2]
    assert P == P[::-1] and min(P) > 0
    return P

def variations(signs):
    nonzero = [s for s in signs if s]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))

def sturm(P):
    f = sp.Poly.from_list(list(reversed(P)), x, domain=sp.ZZ)
    a = f.exquo(f.gcd(f.diff())).primitive()[1]
    degree = a.degree()
    b = a.diff().primitive()[1]
    chain = [a]
    while not b.is_zero:
        chain.append(b)
        power = a.degree() - b.degree() + 1
        # A positive multiple of the *negative* rational remainder.
        r = -sp.sign(b.LC())**power * a.prem(b)
        a, b = b, r.primitive()[1]
    vinf = variations([int(sp.sign(g.LC())) * (-1)**g.degree() for g in chain])
    vzero = variations([int(sp.sign(g.TC())) for g in chain])
    return degree, vinf, vzero

pairs = [(2,4), (3,3), (2,6), (3,5), (4,4), (2,10), (6,6),
         (2,14), (8,8), (2,22), (12,12)]
start = monotonic()
for a, b in pairs:
    P = H(a, b, 0)
    # Independent constant coefficient: signed linear coefficient of
    # the chromatic polynomial sum_t S(a,t) (z)_t (z-t)^b.
    mu_abs = (-1)**(a+b-1) * sum(
        A(a, 0, t) * (-1)**(t-1) * factorial(t-1) * (-t)**b
        for t in range(1, a+1))
    assert P[0] == mu_abs
    d, vi, vz = sturm(P)
    print((a,b), "deg,deg_sqf,V(-inf),V(0) =", (len(P)-1,d,vi,vz),
          "ascending coefficients through center =", P[:(len(P)+1)//2], flush=True)
    if a+b == 6:
        g0 = P[0]
        g1 = P[1] - 4*g0
        g2 = P[2] - 6*g0 - 2*g1
        print("gamma discriminant =", g1*g1 - 4*g0*g2, flush=True)
    if vi-vz < d:
        print("WITNESS", (a,b), "full P ascending =", P, flush=True)
        break
print("seconds =", round(monotonic()-start, 3))
```
