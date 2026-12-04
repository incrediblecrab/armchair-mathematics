```python
from math import prod, isqrt
from collections import Counter
from fractions import Fraction

def products(m, i, j):
    return prod(range(m-j+1, m-i+1)), prod(range(m+i+1, m+j+1))

def first(m, a, b):
    p, q = products(m, a, b)
    return b*b*p - a*a*q

def second(m, a, b):
    p, q = products(m, 0, a)
    return 2*(b*b-a*a)*p - b*b*q

stats = [Counter(), Counter()]
overlaps = []
for b in range(2, 401, 2):
    for a in range(1, isqrt((b*b-1)//2)+1):
        # Odd a: five occupied layers. Even a: five signed forward differences.
        c = stats[a % 2]
        lo, hi = max(b, 4096 + a % 2), b*b-a-1
        if lo > hi:
            continue
        c["pairs"] += 1
        if first(lo, a, b) > 0:
            c["crossing_below_range"] += 1
            continue
        if first(hi, a, b) < 0:
            c["crossing_above_range"] += 1
            continue
        start = lo
        while lo < hi:
            mid = (lo+hi)//2
            if first(mid, a, b) < 0:
                lo = mid+1
            else:
                hi = mid
        m = lo
        if first(m, a, b) == 0:
            c["integer_first_equality"] += 1
            print("first equality (a,b,m); second residual sign:",
                  (a,b,m), (second(m,a,b)>0)-(second(m,a,b)<0))
            if second(m, a, b) == 0:
                A, B = (Fraction(*products(m, 0, j)) for j in (a,b))
                moments = [int(j == 0) - A*((-a)**j+a**j) + B*((-b)**j+b**j)
                           for j in range(5)]
                assert moments == [0,0,0,0,a*a*b*b]
                c["counterexamples"] += 1
                print("HIT n,m,a,b,normalized centered moments:",
                      2*m+int(a%2==0), m,a,b,moments, flush=True)
        else:
            c["strict_overshoot"] += 1
            assert m > start and first(m-1,a,b) < 0
            if second(m-1,a,b) <= 0 <= second(m,a,b):
                overlaps.append((a,b,m-1,m))
print("five layers:", dict(stats[1]))
print("signed jumps:", dict(stats[0]))
print("both real crossings in the same integer bracket:", len(overlaps), overlaps[:20])
```
