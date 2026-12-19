```python
from math import isqrt, perm
from collections import Counter
import sympy as S

lo, hi = 8194, 2**20
counts = Counter()
example = None
for u in range(2, isqrt(hi - 1) + 1, 2):
    # N = u^2+d, so d | 2N(N-1) iff d | 2u^2(u^2-1).
    for d in S.divisors(2*u*u*(u*u - 1)):
        N = u*u + d
        if not (lo <= N <= hi) or (N-u) % 4 != 2:
            continue
        p = (N-u)//2
        e, rem = divmod(2*N*(N-1), d)
        assert not rem
        counts["inner square and odd p"] += 1
        v = isqrt(N+e)
        if v*v != N+e:
            continue
        counts["both squares before q filter"] += 1
        if (N-v) % 4 != 2:
            continue
        q = (N-v)//2
        if not (1 <= q < p < N//2):
            continue
        counts["admissible"] += 1
        L = d*perm(N-q, p-q)
        R = e*perm(p, p-q)
        counts[("L<R", "L=R", "L>R")[(L > R) - (L < R) + 1]] += 1
        if L == R:
            print("HIT (N,p,q,d,e):", (N,p,q,d,e), "equal products in hex:", hex(L), hex(R))
        row = (p-q, N, p, q, d, e, L % 1000000007, R % 1000000007)
        if example is None or row < example:
            example = row
print("inclusive N range:", (lo, hi), "even sizes:", (hi-lo)//2+1)
print({k: counts[k] for k in ("inner square and odd p", "both squares before q filter",
                              "admissible", "L<R", "L=R", "L>R")})
print("shortest gap example (gap,N,p,q,d,e,L mod 1000000007,R mod 1000000007):", example)

# Exact symbolic checks for an obstruction independent of the search cutoff.
N, w, d, e, x, y, m, p, q = S.symbols("N w d e x y m p q")
T = 2*N*(N-1)
A = N-w**2
def packet(j):
    return S.expand(((N-w)*(w+1)**j - (N+w)*(w-1)**j)/2)
assert packet(1) == A
assert S.expand(packet(3) - (T+(3-N)*A-A**2)) == 0
assert S.expand(e*(T-d**2) + d*(T-e**2) - (d+e)*(T-d*e)) == 0

# Each product factor is (1+x)/(1-x), x=(N-2s+1)/(N+1).
s = S.symbols("s", integer=True)
assert S.factor(S.diff(S.log((1+x)/(1-x))-2*x, x) - 2*x*x/(1-x*x)) == 0
assert S.simplify(S.summation(2*(N-2*s+1), (s,q+1,p))
                  - ((N-2*q)**2-(N-2*p)**2)/2) == 0
slack = S.expand((9*T-16*(N+1)**2).subs(N,m+26))
assert slack == 2*m*m+54*m+36
print("9T-16(N+1)^2 at N=m+26:", slack)

# For y=log(e/d)/2, (d+e)/(2(N+1)) = sqrt(T)*cosh(y)/(N+1).
# The previous check puts this >= (4/3)*cosh(y) for N>=26.
# Certify cosh(y)>3y/2 using just its Taylor terms of degrees 0,2,4.
P = 24*(1+y*y/2+y**4/24-3*y/2)
sos = (y*y-S.Rational(3,2))**2 + 15*(y-S.Rational(6,5))**2 + S.Rational(3,20)
assert S.expand(P-sos) == 0
print("24*(1+y^2/2+y^4/24-3y/2) =", sos)
```
