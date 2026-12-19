```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import isqrt
from collections import Counter

# All pairs of distinct interior bridge sites within four edges of the
# midpoint, arms of lengths 1,2,3 independently, modulo reflection.
@cache
def sites(d):
    return tuple(i for i in range(1, d) if abs(2*i-d) <= 8)

@cache
def layouts(d, s):
    return sum(((u,j),(v,l)) <= ((d-v,l),(d-u,j))
               for u,v in combinations(sites(d), 2)
               for j,l in product(range(1,4), repeat=2) if j+l == s)

Q = 1024
sqrt5_hi = F(isqrt(5*Q*Q)+1, Q)

@cache
def lower_gap(d, k):
    # Bound R from above with the supertree carrying a 3-edge arm at
    # EVERY eligible site. Test positive definiteness by leading minors.
    active = set(sites(d))
    def positive(m):
        q2 = Q*Q
        m2 = m*m
        hub = (m2-k*q2, m)
        arm = (m2*m2-3*m2*q2+q2*q2, m*(m2-2*q2))
        a, b, last = 0, 1, 1
        for i in range(d+1):
            A,B = hub if i in (0,d) else arm if i in active else (m,1)
            a,b,last = b,A*b-q2*last*B*a,B
            if b <= 0:
                return False
        return True

    # R(T) >= R(undecorated comet) > k/sqrt(k-1), paper (3.3).
    low = isqrt(k*k*Q*Q//(k-1))
    hi = low+1
    while not positive(hi):
        hi = low+2*(hi-low)
    lo = low
    while hi-lo > 1:
        mid = (lo+hi)//2
        if positive(mid):
            hi = mid
        else:
            lo = mid
    r = F(low,Q)
    delta = r-sqrt5_hi
    assert delta > 0

    # After deleting the hubs the norm is <= sqrt(5): give the u-v
    # segment weight 1, and its four outgoing paths weights q^i,
    # q=(sqrt(5)-1)/2. At either site 1+2q=sqrt(5).
    # In (2.10), M_ii <= 1+k/r^2+delta^-2, gamma >= delta,
    # and b >= 1/p_{d-1}(R) by the nonnegative resolvent walk series.
    a,b = 0,1
    for _ in range(d-1):
        a,b = b,hi*b-Q*Q*a
    p = F(b,Q**(d-1))
    return 2/(p*(1+k/r**2+1/delta**2)+2/delta)

thresholds = (1, 4, 6, 8, 10)
below = Counter()
miss = Counter()
worst = None
total = 0
for n in range(35,200):
    M = max((h-1)**(n-2*h-2) for h in range(3,(n-2)//2+1))
    local = None
    for s in range(2,7):
        for k in range(4,(n-s-4)//2+1):
            d = n-2*k-s-1
            count = layouts(d,s)
            if not count:
                continue
            L = lower_gap(d,k)
            square = M*L*L  # (g(T)/G_n)^2 >= M*L^2 by Theorem 3.1
            item = (square,n,k,d,s)
            if local is None or item < local:
                local = item
            total += count
            for t in thresholds:
                if square <= t*t:
                    below[t] += count
            if square <= 1:
                miss[n,k] += count
    if worst is None or local < worst:
        worst = local
    if n in (35,36,39,50,75,100,150,199):
        val,_,k,d,s = local
        print("n",n,"uniform ratio lower bound floored at 1/1000:",
              isqrt(10**6*val.numerator//val.denominator),
              "weakest bound at (k,d,j+l)",(k,d,s), flush=True)
val,n,k,d,s = worst
print("total layouts",total,"unresolved by ratio threshold",dict(below))
print("global weakest bound (n,k,d,j+l)",(n,k,d,s),
      "floor(1000*bound)",isqrt(10**6*val.numerator//val.denominator))
print("unresolved at threshold 1, by (n,k):",sorted(miss.items())[:80],
      "number of (n,k) groups",len(miss))
```
