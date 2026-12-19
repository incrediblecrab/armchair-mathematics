```python
from collections import defaultdict
from fractions import Fraction as F
from math import comb, prod

# Independent certificate for PSL_9(4): no invariant 2-plane iff the
# characteristic polynomial has no quadratic factor and at most one
# linear factor, counted with multiplicity.
def norm_counts(d):
    M = 4**d - 1
    seen = bytearray(M)
    counts = [0, 0, 0]
    for i in range(M):
        if seen[i]:
            continue
        j, length = i, 0
        while not seen[j]:
            seen[j] = 1
            j = 4*j % M
            length += 1
        if length == d:
            counts[i % 3] += 1
    return counts

def gl(r, Q):
    return prod(Q**r - Q**i for i in range(r))

dp = {(0, 0): F(1)}
for d in range(3, 10):
    Q = 4**d
    # Inverse primary centralizer orders, summed over Jordan partitions
    # of 1, 2 and 3. No higher multiplicity fits in dimension nine.
    w1 = F(1, Q-1)
    w2 = F(1, Q*(Q-1)) + F(1, gl(2, Q))
    w3 = F(1, Q**2*(Q-1)) + F(1, Q**3*(Q-1)**2) + F(1, gl(3, Q))
    for a, N in enumerate(norm_counts(d)):
        coeff = (1, N*w1, N*w2 + comb(N, 2)*w1**2,
                 N*w3 + N*(N-1)*w2*w1 + comb(N, 3)*w1**3)
        new = defaultdict(F)
        for (n, h), mass in dp.items():
            for e in range((9-n)//d + 1):
                new[n+d*e, (h+a*e) % 3] += mass*coeff[e]
        dp = new

no_linear = 3*dp[9, 0]
one_linear = sum(dp[8, h] for h in range(3))  # unique scalar restores det=1
delta = no_linear + one_linear
assert delta == F(49336063537922116, 114189667093002501)
print("PSL_9(4), k=2: no linear factor, one linear factor, total:",
      no_linear, one_linear, delta)

# Shorten the all-ranks sieve and strengthen its target to 2/7.
# beta_d is the largest fraction of a norm fibre lost to proper subfields.
# For q>=3, beta_d <= 3^(1-ceil(d/2)), summing to 1 over d>=3.
# For q=2 use exact deficits through d=7 and the geometric tail afterwards.
roots = {}
for d in range(1, 8):
    roots[d] = 2**d-1 - sum(roots[b] for b in roots if d % b == 0)
beta = {d: 1-F(roots[d], 2**d-1) for d in range(3, 8)}
total = sum(beta.values()) + F(3, 8)
print("binary deficits:", [str(v) for v in beta.values()],
      "sum including upper bound for d>=8:", total)
assert total <= 1
assert max(beta.values()) <= F(1, 3)
assert max(beta[d] for d in (5, 6, 7)) <= F(1, 7)
# Thus uniformly alpha_d=1-beta_d >= 2/3 for d>=3 and >=6/7 for d>=5.

c = F(2, 7)
base = {(4, 2): 2*F(2, 3)/4,
        (5, 2): (F(2, 3)+F(6, 7))/5,
        (6, 3): (F(2, 3)+2*F(6, 7))/6}
print("endpoint-only bounds when n-k+1<5:",
      {key: str(v) for key, v in base.items()})
assert min(base.values()) > c

# Otherwise the k terms d=n-k+1,...,n each contribute >=6/7.
# Of the remaining terms, at least n-2k-2 (k>=3), or n-5 (k=2),
# have residual GL derangement mass >=c. Their total alpha deficit is <=1.
slack2 = 2*F(6, 7) - 6*c
slack3 = 3*F(6, 7) - 9*c
slope = F(6, 7)-2*c
print("lower bounds for n*(delta-2/7): k=2:", slack2,
      "; k>=3:", slack3, "+ (k-3)*", slope)
print("uniform margin over 89/325:", c-F(89, 325))
assert min(slack2, slack3, slope) >= 0 and c > F(89, 325)
```
