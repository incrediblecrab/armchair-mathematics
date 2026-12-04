```python
from fractions import Fraction as Q
from math import ceil, factorial

# Degree-one LMN Corollary 2: X < a * max(log(b') + u, L)^2,
# where X = s/max(1, log(k)) and b' = X + 1/log(p) < X + 1.
a, u, L = 3 * Q(2434, 100), Q(14, 100), 21
C = a * L**2

# Rational bounds for e: after 1/4!, successive term ratios are <= 1/5.
e_lo = sum(Q(1, factorial(j)) for j in range(4))
e_hi = e_lo + Q(1, factorial(4)) / (1 - Q(1, 5))
assert 2 < e_lo < e_hi < 3
assert e_hi**10 < C + 1 < e_lo**11  # 10 < log(C+1) < 11

# On X >= C, the derivative of (log(X+1)+u)^2/X has the sign of
# 2X/(X+1) - (log(X+1)+u), which is strictly below 2-(10+u).
assert 2 - (10 + u) < 0
log_branch_upper = a * (11 + u)**2 / C
assert log_branch_upper < 1 and a * L**2 / C == 1
print("Exact normalized cutoff C:", C)
print("At C: constant branch / C = 1; log branch / C <", log_branch_upper)
print("Both ratios strictly decrease on [C, infinity).")

# Retaining p in D/M < 2^(1/3)/(pkq*p^(s/3)) gives
# |Lambda| < p^(-(s+3)/3), since kq >= 4. For X < C the LMN
# maximum is 21, so s+3 < C*max(1, log(k)).
print("For k=2, largest integer s not excluded:", ceil(C - 3) - 1)
```
