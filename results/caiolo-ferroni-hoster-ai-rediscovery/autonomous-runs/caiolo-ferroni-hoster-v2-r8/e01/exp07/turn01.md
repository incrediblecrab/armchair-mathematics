```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import sympy as sp

z = sp.Symbol("z")

def sturm_certificate(P):
    Q = P.sqf_part()
    A, B = Q, Q.diff()
    chain = [A]
    while not B.is_zero:
        chain.append(B)
        R = A.prem(B)
        if R.is_zero:
            break
        # prem = LC(B)^(deg(A)-deg(B)+1) times the ordinary remainder.
        if B.LC() > 0 or (A.degree() - B.degree() + 1) % 2 == 0:
            R = -R
        A, B = B, R.primitive()[1]
    left = [int(sp.sign(p.LC())) * (-1)**p.degree() for p in chain]
    right = [int(sp.sign(p.TC())) for p in chain]
    def variations(s):
        s = [v for v in s if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    return Q.degree(), left, right, variations(left) - variations(right)

start = monotonic()
T = [None, [1]]
c = [0, 1]
checked = total_negative = 0

for n in range(2, 129):
    c = [0] + [(n-1)*(c[b] if b < n else 0) + c[b-1]
               for b in range(1, n+1)]
    delta = [0]*n
    H = [0]*(n-1)
    for b in range(1, n):
        for j, v in enumerate(T[b]):
            w = c[b]*v
            H[j] += w
            if n-b >= 2:
                delta[j+1] += w
                delta[j+n-b] -= w
    T.append(list(accumulate(delta))[:n-1])
    H = [a+b for a, b in zip(H, T[n])]
    d = n-2
    assert H == H[::-1] and H[0] == factorial(n-1)

    g = []
    for k in range(d//2 + 1):
        g.append(H[k] - sum(g[j]*comb(d-2*j, k-j) for j in range(k)))
    if n == 8:
        assert g == [14*v for v in (360, 10537, 29766, 6120)]
    if n < 9:
        continue

    P = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)
    assert P.degree() == d//2 and P.TC() > 0
    intervals = P.primitive()[1].intervals(fast=True)
    neg = [(ab, m) for ab, m in intervals if ab[1] <= 0]
    if sum(m for _, m in neg) != P.degree():
        qdeg, left, right, count = sturm_certificate(P)
        print("DEFICIT", n, "Gamma ascending", g, "square-free degree", qdeg,
              "Sturm signs at -infinity and 0", left, right,
              "distinct negative roots", count, flush=True)
        break

    checked += 1
    total_negative += len(neg)
    if n in (9, 10):
        print("n", n, "Gamma ascending", g, "exact isolating intervals", neg,
              "Sturm (deg Q, signs at -infinity, signs at 0, count)",
              sturm_certificate(P), flush=True)
    if n % 16 == 0 or monotonic()-start > 210:
        print("through", n, "cases", checked, "distinct negative gamma roots summed",
              total_negative, "elapsed seconds", round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 210:
        break
print("last n processed", n, "cases certified without deficit", checked, flush=True)
```
