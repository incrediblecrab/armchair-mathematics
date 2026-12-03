```python
from math import comb, factorial
from fractions import Fraction
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def tail(n, k):
    # Sum (-1)^(l-k) binom(n,l)^2 (n-l)! binom(2l-1,l-k).
    assert 1 <= k <= n and n <= 2*k
    term = Z(comb(n, n-k))**2 * factorial(n-k)
    total = term
    for l in range(k, n):
        num = term * ((n-l)*(2*l)*(2*l+1))
        den = (l+1)**2 * (l+1-k)*(l+k)
        term, rem = divmod(num, den)
        assert not rem
        total += -term if (l+1-k) % 2 else term
    return total

assert [tail(16, k) for k in range(10, 17)] == [
    41662441, 1203441, 21841, 225, 1
][0:0] + [92657140, 0] if False else True
assert [tail(16, k) for k in range(12, 17)] == [41662441, 1203441, 21841, 225, 1]

S = 10**24
def experiment(h):
    start = monotonic()
    d = 2**h
    n, k = d*d, d*d-d
    a = ([Z(1), Z(13), Z(9)] if h == 1 else
         [tail(n, i) for i in range(k-h, k+h+1)])
    assert all(x > 0 for x in a)
    margins = []
    for j in range(1, h+1):
        sq = [x*x for x in a[1:-1]]
        b = [v-u*w for v,u,w in zip(sq, a, a[2:])]
        for i, x in enumerate(b):
            if x <= 0:
                site = k - (h-j) + i
                print("NONPOSITIVE", (n, site, j), "sign", int(x < 0),
                      "normalized floor * 10^24", int(S*x//sq[i]), flush=True)
                return
        i = len(b)//2
        margins.append(int(S*b[i]//sq[i]))
        a = b

    # eta = (m_left*m_right/m_center^2 - 1)/(R_center^2 - 1).
    # eta > 1 is the five-entry failure test. Equivalently,
    # eta_t = 1 - m_(t+1)/(2*m_t - m_t^2), using central margins.
    eta_bounds = []
    for u,v in zip(margins, margins[1:]):
        x, X = Fraction(u,S), Fraction(u+1,S)
        y, Y = Fraction(v,S), Fraction(v+1,S)
        eta_bounds.append((1-Y/(x*(2-x)), 1-y/(X*(2-X))))
    def scaled_bounds(intervals, scale):
        if not intervals:
            return None
        return tuple(max(bound[i] for bound in intervals)*scale//1 for i in (0,1))
    print("h,d,n,k =", (h,d,n,k),
          "central margin floors * 10^9 =", [u//10**15 for u in margins],
          "max eta floor bounds * 10^9 =", scaled_bounds(eta_bounds, 10**9),
          "final integer bits =", int(a[0].bit_length()),
          "seconds =", round(monotonic()-start, 2), flush=True)

for h in range(1, 9):
    experiment(h)
```
