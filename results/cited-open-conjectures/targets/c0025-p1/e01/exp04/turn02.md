```python
from fractions import Fraction as F

c = F(89, 325)

# Mark one degree-d primary contribution in the cycle index.
# Keeping just the first log-derivative term for each d>k gives
# n*delta(n,k | det=a) >= sum_{d>k} alpha[d]*delta_GL(n-d,k),
# alpha[d] = min_a d*(q-1)*N(d,a)/(q**d-1).
# Test whether this sieve rules out the entire higher-Grassmannian family.
alpha = {}
binary_roots = {}
for d in range(1, 17):
    binary_roots[d] = 2**d - 1 - sum(
        binary_roots[b] for b in range(1, d) if d % b == 0
    )
    if d >= 3:
        # In a norm fibre the proportion lost to proper subfields is at most
        # sum_{b<=floor(d/2)} q**b / ((q**d-1)/(q-1))
        # <= q**(1-ceil(d/2)). Treat q=2 exactly, and q>=3 uniformly.
        alpha[d] = min(F(binary_roots[d], 2**d-1),
                       1 - F(1, 3**((d+1)//2-1)))

def rest(u, k):
    if u < k:
        return F(1)
    if u == k:
        return F(0)
    if u == k+1:
        # A GL_3(q) matrix misses dimension 2 iff irreducible:
        # (q**3-q)/(3*(q**3-1)) >= 2/7 for all q>=2.
        return F(2, 7) if k == 2 else F(0)
    # Both k and u-k are >=2; use the inductive lower bound.
    return c

low = {}
for n in range(4, 17):
    for k in range(2, n//2 + 1):
        low[n,k] = sum(alpha[d]*rest(n-d,k) for d in range(k+1, n+1))/n
print("Small-rank universal sieve: cases, failures, worst case, exact bound")
worst = min(low, key=low.get)
print(len(low), [(i,str(v)) for i,v in low.items() if v <= c],
      worst, low[worst], "gap", low[worst]-c)
print("rank minima:", [(n, str(min(v for (r,k),v in low.items() if r==n)))
                       for n in range(4,17)])

# For n>=17, sum of all possible alpha deficits for d>=3 is <=
# 2*(1/2+1/4+...) = 2. The k terms with n-d<k get weight 1.
# For k>=3 each such d>=10, so each loses <=1/16.
# At least n-2*k-2 other terms get weight c.
slope = 1 - 2*c - F(1,16)
slack3 = 3*slope - 4*c
# For k=2 the two full-weight terms have d>=16, losing <=1/128 each;
# n-5 terms get weight >=c, including the GL_3 complement.
slack2 = 2 - 7*c - F(2,128)
print("n>=17: lower bounds on n*(delta-c): k=2,", slack2,
      "; k>=3,", slack3, "+ (k-3)*", slope)
print("uniform induction closes:", min(low.values()) > c and
      min(slack2, slack3, slope) > 0)
```
