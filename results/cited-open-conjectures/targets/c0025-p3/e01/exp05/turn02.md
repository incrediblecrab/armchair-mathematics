```python
from fractions import Fraction as F
from math import factorial, prod
from collections import Counter

record = F(2789, 6480)
bounds = []
for k in range(2, 18):
    # q[m][p]: fraction in S_m with all cycles longer than k
    # and number of cycles congruent to p mod 2.
    q = [(F(1), F(0))]
    for m in range(1, 75):
        row = tuple(sum((q[t][1-p] for t in range(m-k)), F(0)) / m
                    for p in (0, 1))
        q.append(row)
        if m > k:
            assert all(m*row[p] == (m-1)*q[m-1][p] + q[m-k-1][1-p]
                       for p in (0, 1))

    # Convex recurrence propagates both minima from this window forever.
    # For n >= 73 and 0 <= s < k, n-s >= 74-k.
    window = q[74-k:75]
    P = min(min(row) for row in window)
    B = min(sum(row) for row in window)
    # s = number of letters in cycles of length <= k.
    # s=0,1: need even complement; s>=2: either complement parity works
    # for half the permutations on the s letters. All s<k are disjoint.
    lower = 4*P + (k-2)*B
    bounds.append((lower, k))
    print("k", k, "tail bound > 7/16:", lower > F(7, 16),
          "bound > record:", lower > record)
print("weakest tail bound (bound,k):", min(bounds))

# For k>=18, discard s=0,1. B_m >= 1/(2k+1) for all m>=k+1:
# the initial window m=k+1,...,2k+1 has B_m=1/m (one cycle),
# and B_m obeys the sum of the two convex recurrences above.
print("large-k bound at k=18:", F(16, 37), "excess over record:", F(16, 37)-record)

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for j in range(lo, n+1):
        for rest in partitions(n-j, j):
            yield (j,) + rest

D = 0
for parts in partitions(9):
    c = Counter(parts)
    if (9-len(parts)) % 2 == 0 and c[2] == 0 and c[1] < 2:
        size = factorial(9) // prod(j**a * factorial(a) for j,a in c.items())
        print("A9 deranging cycle type and element count:", parts, size)
        D += size
assert F(2*D, factorial(9)) == record
print("D =", D, "650D =", 650*D, "89*9! =", 89*factorial(9))
```
