```python
from math import isqrt
from collections import Counter

# Extend the same redistribution test to every admissible (n,k,j) in
# the paper's unresolved range. One certified smaller comet suffices
# to reject a candidate; inconclusive cases get saved for isolation.
S, Q = 1 << 400, 1 << 18
S2 = S*S
targets = {}
for n in range(21, 200):
    M, h = max(((h-1)**(n-2*h-2), h) for h in range(3, (n-2)//2+1))
    u = isqrt(S2//M) + 1
    assert u*u*M > S2
    targets[n] = (u, h)  # g(C(h,n-2h)) <= 1/sqrt(M) < u/S (Thm 3.1)

# Put x=s+1/s, y=s^2, m=k-j, L=ell-3. Eliminating the branches
# contributes [x^(k-1)(x^2-m)]^2 to the full determinant, then the
# path interior contributes p_(L-1)(x). The two remaining Schur
# eigenvalues, divided by s, are
#     even: B(y) - (1-1/y)/(s^L+1)
#      odd: B(y) + (1-1/y)/(s^L-1)
# where B(y)=1-j/(y+1)-(y+1)/((y+1)^2-my). These follow by the
# path determinant recurrence and include L=1. At s>1, x^2>m,
# all eliminated pivots are positive. Therefore an even negative
# value certifies lambda1>x, and an odd positive value certifies
# lambda2<x (at most one remaining negative or zero pivot).

def BD(a, m, j):  # B((a/S)^2) as an exact numerator/denominator
    y = a*a
    t = y+S2
    e = t*t-m*y*S2
    return (t-j*S2)*e-t*t*S2, t*e

def center(m, j):
    # First grid point above the zero of B on the pole-free interval.
    # B is increasing there and tends to 1; below the pole reject e<=0.
    lo, hi = S, (isqrt(m+j+3)+2)*S
    while hi-lo > 1:
        a = (lo+hi)//2
        p, d = BD(a,m,j)
        if d > 0 and p > 0:
            hi = a
        else:
            lo = a
    return hi

miss = []
tested = Counter()
for k in range(2, (199-4)//2+1):
    for j in range(1, k):
        m = k-j
        c = center(m,j)
        # Uniform outward bounds on s for this pair of end branches.
        low = c*Q//S-Q//64
        high = (c*Q+S-1)//S+Q//64
        assert low > Q
        a2, w = low*low, low*low-Q*Q
        # 1-s^-2 >= w/a2; powers[L]/Q >= (high/Q)^L.
        powers = [Q]
        for L in range(1, 199-2*k-2):
            powers.append((powers[-1]*high+Q-1)//Q)
        for n in range(max(21, 2*k+4), 200):
            tested[n] += 1
            L = n-2*k-3
            u, h = targets[n]
            step = u*a2//(2*w)+1
            left, right = c-step, c+step
            assert left*Q >= low*S and right*Q <= high*S
            # x(right/S)-x(left/S) >= (2*step/S)*w/a2 > u/S.
            pn, pd = BD(right,m,j)
            mn, md = BD(left,m,j)
            v = (Q+powers[L])*a2
            z = w*Q
            if not (pd > 0 and md > 0 and pn*v < pd*z and -mn*v < md*z):
                miss.append((n,k,j,h))

print("orders", len(tested), "parameter triples", sum(tested.values()),
      "certified worse than a same-order comet", sum(tested.values())-len(miss),
      "inconclusive", len(miss))
print("inconclusive by order", sorted(Counter(n for n,k,j,h in miss).items()))
print("first inconclusive (n,k,j,comparison comet k)", miss[:80])
```
