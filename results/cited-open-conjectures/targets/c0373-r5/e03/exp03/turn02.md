```python
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def tail(n, k):
    assert 1 <= k <= n <= 2*k
    r = n-k
    term = Z(comb(n, r))**2 * factorial(r)
    total = term
    for s in range(1, r+1):
        l = k+s-1
        term, rem = divmod(term*(n-l)*(2*l)*(2*l+1),
                           (l+1)**2*s*(l+k))
        assert not rem
        total += -term if s % 2 else term
    return total

def partitions(r, cap):
    if not r:
        yield ()
    for v in range(min(r, cap), 0, -1):
        for rest in partitions(r-v, v):
            yield (v,) + rest

def hook_check(n, k):
    r = n-k
    mult = comb(n, r)*factorial(r)
    ans = 0
    for mu in partitions(r, k):
        cols = [sum(v > j for v in mu) for j in range(mu[0] if mu else 0)]
        hooks = prod(v-j+cols[j]-i-1 for i,v in enumerate(mu) for j in range(v))
        num = mult * prod(k-j for j in range(len(cols)))
        den = hooks * prod(k-j+c for j,c in enumerate(cols))
        f, rem = divmod(num, den)
        assert not rem
        ans += f*f
    return ans

S, T = 10**30, 10**12
def run(h):
    start = monotonic()
    d = 2**h
    n, k = d*d, d*d-d
    a = ([Z(1), Z(13), Z(9)] if h == 1 else
         [tail(n, i) for i in range(k-h, k+h+1)])
    if h <= 4:
        assert a == [hook_check(n, i) for i in range(k-h, k+h+1)]
    assert min(a) > 0
    margins = []
    for j in range(1, h+1):
        sq = [v*v for v in a[1:-1]]
        b = [v-u*w for v,u,w in zip(sq, a, a[2:])]
        if min(b) <= 0:
            i = next(i for i,v in enumerate(b) if v <= 0)
            print("NONPOSITIVE (n,k,j), floor(10^30*(v^2-uw)/v^2):",
                  (n, k-h+j+i, j), int(S*b[i]//sq[i]), flush=True)
            return False
        i = len(b)//2
        margins.append(int(S*b[i]//sq[i]))
        a = b

    # For successive central margins x,y, eta=1-y/[x(2-x)].
    # Bound eta with rationals from the integer-division enclosures.
    intervals = []
    for u,v in zip(margins, margins[1:]):
        x, X = Fraction(u,S), Fraction(u+1,S)
        y, Y = Fraction(v,S), Fraction(v+1,S)
        intervals.append((1-Y/(x*(2-x)), 1-y/(X*(2-X))))
    if intervals:
        lo = max(p for p,q in intervals)
        hi = max(q for p,q in intervals)
        worst = [t for t,(p,q) in enumerate(intervals) if q >= lo]
        stats = (min(p for p,q in intervals)*T//1, lo*T//1, hi*T//1, worst)
    else:
        stats = None
    print("h,n,k", (h,n,k),
          "base/final margin floors *10^12", (margins[0]*T//S, margins[-1]*T//S),
          "eta (min lower floor, max lower/upper floors) *10^12, argmax depths", stats,
          "final bits, mod 1000000007", (int(a[0].bit_length()), int(a[0]%1000000007)),
          "sec", round(monotonic()-start, 3), flush=True)
    return True

for h in range(1, 11):
    if not run(h):
        break
```
