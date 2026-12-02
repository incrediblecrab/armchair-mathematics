```python
from functools import cache
from itertools import accumulate
from math import comb
from collections import Counter
import sympy as sp

R = 37
W = 2
x = sp.Symbol("x")

@cache
def rows(a, b):
    # (i,j) -> coefficients of u^i v^j in (S,B).
    if a == b == 0:
        return {(0, 0): (1, 1)}
    if a:
        prev = rows(a-1, b)
        factors = [(0, 0, 2, 1), (1, 0, 1, 1)]
    else:
        prev = rows(0, b-1)
        factors = [(0, 0, 3, 1), (1, 0, 3, 3), (0, 1, 1, 1)]
    out = {}
    for (i, j), (s, t) in prev.items():
        for di, dj, cs, ct in factors:
            key = i+di, j+dj
            u, v = out.get(key, (0, 0))
            out[key] = u+cs*s, v+ct*t
    return out

@cache
def H(kind, a, b):
    r = a + 2*b + int(kind != W)
    if r == 0:
        return (1,)
    delta = [0]*(r+2)
    for (i, j), (S, B) in rows(a, b).items():
        D = comb(b, j)*3**(b-j) if kind == 0 and i == a+b-j else 0
        terms = ((W, B),) if kind == W else ((0, D), (1, S-D), (W, B-D))
        for t, N in terms:
            d = r - (i + 2*j + int(t != W))
            if not N or not d:
                continue
            assert N > 0 and d > 0
            c = N if d % 2 else -N
            for k, h in enumerate(H(t, i, j)):
                delta[k] += c*h
                delta[k+d+1] -= c*h
    h = list(accumulate(delta))[:r+1]
    h[r] += (-1)**r
    assert h.pop() == 0 and h == h[::-1]
    constant = 2**b if kind == W else 2**a*3**b - (2**b if kind == 0 else 0)
    assert h[0] == constant > 0
    return tuple(h)

def gamma(h):
    # H(x) = (1+x)^d G(x/(1+x)^2), computed by triangular inversion.
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i] - sum(v*comb(d-2*j, i-j) for j, v in enumerate(g)))
    return sp.Poly.from_list(g[::-1], x, domain=sp.ZZ)

def sturm(P):
    Q = P.sqf_part()
    A, B = Q, Q.diff()
    chain = [A]
    while not B.is_zero:
        chain.append(B)
        # Positive leading coefficient makes prem a positive multiple of rem.
        divisor = B if B.LC() > 0 else -B
        A, B = B, (-A.prem(divisor)).primitive()[1]
    def variations(vals):
        signs = [1 if v > 0 else -1 for v in vals if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (Q.degree(),
            variations([f.LC()*(-1)**f.degree() for f in chain]),
            variations([f.eval(0) for f in chain]))

counts = Counter()
root_total = nonsimple = 0
for r in range(7, R+1):
    for n in range(2, (r-3)//2+1):
        m = r-1-2*n
        h = H(0, m, n)
        G = gamma(h)
        qdeg, vm, vz = sturm(G)
        if vm-vz != qdeg:
            P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
            d, a, b = sturm(P)
            assert a-b < d
            print("COUNTEREXAMPLE", (m, n), "H ascending", h,
                  "squarefree H degree, V(-inf), V(0):", (d, a, b), flush=True)
            raise SystemExit
        # Each distinct negative gamma root lifts to two negative reciprocal roots.
        minus_one_mult = r-1-2*G.degree()
        distinct = 2*qdeg + int(minus_one_mult > 0)
        counts[r] += 1
        root_total += distinct
        nonsimple += int(distinct != r-1)
        if (m, n) == (2, 2):
            print("sample H ascending", h, "gamma ascending", G.all_coeffs()[::-1],
                  "gamma Sturm (degree,V-,V0)", (qdeg, vm, vz), flush=True)
        if r == R and n in (2, 9, 17):
            print("boundary", (m, n), "H(0)", h[0], "distinct negative roots", distinct,
                  "gamma Sturm", (qdeg, vm, vz), flush=True)
    if r in (15, 25, R):
        print("through rank", r, "cases", sum(counts.values()),
              "sum of distinct negative roots", root_total,
              "polynomials with repeated roots", nonsimple, flush=True)
```
