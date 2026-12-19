```python
from fractions import Fraction as F
from math import comb, factorial, isqrt

def count(n, a):
    r = n - a
    assert 0 <= r and n < 2*a + 2  # Lemma 3.7: no overcount
    # Unsigned term i is binom(2a+2i-1,i) * binom(n,a+i)^2 * (r-i)!.
    term = comb(n, a)**2 * factorial(r)
    total = term
    for i in range(1, r + 1):
        m = a + i
        num = (2*m - 2) * (2*m - 1) * (r - i + 1)
        den = i * (2*a + i - 1) * m*m
        term, rem = divmod(term * num, den)
        assert rem == 0
        total += -term if i % 2 else term
    assert term == comb(2*n - 1, r) and total > 0
    return total

scale = 10**60
sqrt_lo = F(isqrt(2 * scale**2), scale)
sqrt_hi = sqrt_lo + F(1, scale)

def log_ratio_bounds(N, D):
    # Bound log(N/D) using alternating polynomials at rational endpoints.
    assert D < N < 2*D
    h = scale * (N - D) // D
    x, y = F(h, scale), F(h + 1, scale)
    def partial(z, m):
        return sum((-1)**(i-1) * z**i / i for i in range(1, m+1))
    return partial(x, 10), partial(y, 11)

def floor8(lo, hi):
    a, b = (lo * 10**8).__floor__(), (hi * 10**8).__floor__()
    assert a == b, (a, b)
    return a

print("R[a]=P[a]^2/(P[a-1]*P[a+1]); C[a]=log R[a]")
print("j n k | floor(10^20 R[a]), a=k,k+1 | exact sign(R[k+1]-R[k])"
      " | floor(10^8 n^4 (C[k+1]-C[k]))"
      " | floor(10^8 (n^2 C[a]-n(3+2sqrt(2)))), a=k,k+1", flush=True)

p, q = 1, 0
for j in range(1, 15):
    p, q = p + 2*q, p + q
    if j < 10:
        continue
    assert p*p - 2*q*q == (-1)**j and p % 2 == 1
    n = (p + 1)//2
    k = 2*n + 1 - q
    A, B, C, D = (count(n, a) for a in range(k - 1, k + 3))
    N0, D0, N1, D1 = B*B, A*C, C*C, B*D
    cross = N1*D0 - N0*D1
    L0, H0 = log_ratio_bounds(N0, D0)
    L1, H1 = log_ratio_bounds(N1, D1)
    correction = [
        floor8(n*n*lo - n*(3 + 2*sqrt_hi), n*n*hi - n*(3 + 2*sqrt_lo))
        for lo, hi in [(L0, H0), (L1, H1)]
    ]
    print(j, n, k, "|", 10**20*N0//D0, 10**20*N1//D1,
          "|", (cross > 0) - (cross < 0),
          "|", floor8(n**4*(L1-H0), n**4*(H1-L0)),
          "|", *correction, flush=True)
```
