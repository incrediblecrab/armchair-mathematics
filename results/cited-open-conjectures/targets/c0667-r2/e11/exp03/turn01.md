```python
from fractions import Fraction as F
from math import isqrt

P = 316
D = 1 << P
S = 1 << 48

def comet_brackets(n):
    k, m = 22, n - 46  # m internal path vertices after deleting both hubs
    def above(a):
        assert a > 2 * D
        prev, cur = 0, 1
        for _ in range(m):
            prev, cur = cur, a * cur - (prev << (2 * P))
        # Signs of the two eigenvalues of the hub Schur complement at a/D.
        diag = (a*a - k*D*D)*cur - ((a*prev) << (2*P))
        off = a << ((m+1)*P)
        assert diag != off and diag != -off
        return int(diag < off) + int(diag < -off)

    center = isqrt((k*D)**2 // (k-1))
    width = 2 + isqrt(D*D // (k-1)**m)
    left, right = center-width, center+width
    assert above(left) == 2 and above(right) == 0
    def root(j):
        a, b = left, right
        while b-a > 1:
            c = (a+b)//2
            if above(c) >= j:
                a = c
            else:
                b = c
        assert above(a) == j and above(b) == j-1
        return a
    return root(1), root(2)

def sqrt_down(x):
    return isqrt((x.numerator*S*S)//x.denominator)

def p_down(a):
    # p(R) = sqrt(y) = (R + sqrt(R^2-4))/2, in units of 1/S.
    return (a + isqrt(a*a - 4*S*S))//2

def p_up(a):
    return (a + isqrt(a*a - 4*S*S) + 2)//2

def ratio_bound(n, N, M, beta_lo, R_lo, R_hi, U):
    t = n-N-M-4
    assert t >= 0
    b = beta_lo
    amp = F(b*(b-S), S*((n-2)*S-2*b))
    p, q = p_down(R_lo), p_up(R_hi)
    return amp * F(p*p-S*S, p*p)**2 * F(S, q)**t / U

for n in range(170, 175):
    a, b = comet_brackets(n)
    U = F(a-b+1, D)
    assert 0 < 28*U < 1 and U*S < 1
    print(f"n={n}: {a-b-1} < 2^{P} g(comet) < {a-b+1}")

    # The other floor is at least N-1. Thus (6.3) implies 2N+3 <= n.
    rows = {"below": [], "at_or_above": []}
    for N in range(16, (n-3)//2+1):
        cap = N + F(3, N-5) + 28*U
        assert cap < N+1
        x = sqrt_down(F(N))
        # Partition at the EXACT R = sqrt(N)+U. Round only to evaluate
        # smooth factors. The crossing itself uses the larger floor bound.
        cases = [
            ("below", max(16, N-1), max(4*S, x-1), x, x+2),
            ("at_or_above", N, x, x, sqrt_down(cap)+1),
        ]
        for side, M, beta_lo, R_lo, R_hi in cases:
            if n-N-M-4 < 0:  # Impossible by (6.3).
                continue
            v = ratio_bound(n, N, M, beta_lo, R_lo, R_hi, U)
            rows[side].append((v, N))
    for side, pairs in rows.items():
        v, N = min(pairs)
        print(side, "bins", len(pairs), "worst_N", N,
              "floor(10^6 * certified_lower/U)", (10**6*v)//1,
              "uncleared_N", [j for w, j in pairs if w <= 1])
```
