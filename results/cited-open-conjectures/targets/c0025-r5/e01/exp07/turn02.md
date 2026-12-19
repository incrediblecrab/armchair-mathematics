```python
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial

# Extend the scan to unbounded n,k in the same search region.
# For a fixed k-set S and its stabilizer H in A_n, let f(g) be the number
# of fixed k-sets. Double counting (g,S') with g fixing S', weighted by
# 1/f(g), gives delta = E_H[1 - 1/f(g)].
#
# If the restrictions to S and its complement have respectively a,c fixed
# points and b,d transpositions, the subset-sum multiplicities for sizes
# 1 and 2 give this many distinct fixed k-sets by exchanging equal sizes:
def contribution(a, b, c, d):
    f_lower = 1 + a*c + (comb(a, 2)+b)*(comb(c, 2)+d)
    return 1 - Q(1, f_lower)

# A uniform member of H has restrictions of common, uniformly chosen sign;
# conditional on that sign they are independent. Build a lower distribution
# for (fixed points, transpositions) valid for BOTH signs at every size >= M.
A, B, t = 4, 2, 7
M = A + 2*B + 2*t + 2
# In either sign class on >=2*t+2 letters, the expected number of sets of
# i disjoint occurring 1- or 2-cycles is (3/2)^i/i! for i<=t: after
# specifying the cycles at least two letters remain to balance parity.
# Odd Bonferroni truncation therefore lower-bounds P(no such cycles).
beta = sum((-Q(3, 2))**i / factorial(i) for i in range(t+1))
assert beta > 0
# Specify a fixed points and b transpositions, then forbid any more.
large = {(a,b): beta / (factorial(a)*2**b*factorial(b))
         for a in range(A+1) for b in range(B+1)}
assert sum(large.values()) <= 1

@cache
def against_large(a, b):
    return sum(w * contribution(a,b,c,d) for (c,d), w in large.items())

# For a smaller k-side compute its exact cycle statistics by exposing the
# cycle of the least letter. Since 'large' works for either sign on the
# complement, averaging the two signs here gives the ordinary S_k law.
counts = [{(0,0): 1}]
for m in range(1, M):
    row = {}
    for j in range(1, m+1):
        ways = factorial(m-1) // factorial(m-j)
        for (a,b), count in counts[m-j].items():
            key = (a + (j == 1), b + (j == 2))
            row[key] = row.get(key, 0) + ways * count
    assert sum(row.values()) == factorial(m)
    counts.append(row)

mixed = []
for k in range(2, M):
    lb = sum(Q(x, factorial(k))*against_large(a,b)
             for (a,b), x in counts[k].items())
    mixed.append((lb,k))
both = sum(w*against_large(a,b) for (a,b), w in large.items())
cut = Q(89,325)
lb, k = min(mixed)
print("large-size cutoff, Bonferroni constant:", M, beta)
print("2<=k<M, n-k>=M: worst k, exact lower bound:", k, lb)
print("k>=M, n-k>=M: exact lower bound:", both)
print("common lower bound rounded DOWN to 1/10000:",
      Q((10000*min(lb,both))//1, 10000))
print("exceptions to certificate:", [k for v,k in mixed if v <= cut],
      "both large passes:", both > cut)

# Since k<n/2, the only other pairs have n-k<M. Check explicitly that
# every such pair in the requested region was in the completed exact scan.
remaining = [(n,k) for k in range(2,M) for n in range(5,k+M)
             if 325*k < 89*n]
assert all(k<=19 and n <= (200 if k<=6 else 120 if k<=12 else 76)
           for n,k in remaining)
print("finite remainder: count, largest n, largest k:",
      len(remaining), max(n for n,k in remaining), max(k for n,k in remaining))
```
