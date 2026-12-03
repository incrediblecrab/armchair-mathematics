```python
from fractions import Fraction
from itertools import accumulate
from bisect import bisect_right

# In the tensor basis {h,e} on each bit, a frame entry with row/column
# masks u,v is q_u q_v times the Fourier moment at u-v.
# Use integer coordinates in Q[z]/(z^(N/2)+1) for exact moments.
for k in range(2, 6):
    N = 1 << k
    for ell in range(k):
        p = 1 << ell
        L = N // p
        a = [(s*s + 3*s) % 11 for s in range(p)]
        def moment(d, indices, weight):
            out = [0]*(N//2)
            for s in indices:
                j = (s*d) % N
                out[j % (N//2)] += (1 if j < N//2 else -1)*weight(s)
            return tuple(out)
        full = {d: moment(d, range(N), lambda s: a[s%p]) for d in range(1-N,N)}
        high = {d: moment(L*d, range(p), lambda s: L*a[s]) for d in range(1-p,p)}
        zero = (0,)*(N//2)
        for u in range(N):
            for v in range(N):
                assert full[u-v] == (high[u//L-v//L] if u%L==v%L else zero)
print("Exact periodic-activity tensor factorization verified through N=32.")

# For common activity 2^(tau*N), the limiting resolvent profile is
# governed by the fair-bit series S = 2 sum_{r>=1} r*2^(-r)*b_r.
# Give certified dyadic enclosures for Pr(S > tau), bounding the omitted tail.
m = 18
sums = [0]
for r in range(1,m+1):
    w = 2*r*(1 << (m-r))
    sums += [u+w for u in sums]
sums.sort()
n = len(sums)
tail = 2*(m+2)   # in units 2^-m
for tau in [Fraction(1,2),Fraction(1),Fraction(2),Fraction(3),Fraction(7,2)]:
    t = tau*n
    lo = Fraction(n-bisect_right(sums,t),n)
    hi = Fraction(n-bisect_right(sums,t-tail),n)
    print("tau =",tau, "  Pr(S > tau) in", (str(lo),str(hi)))
```
