```python
from fractions import Fraction

# V starts with weights of magnitude 2^(-3); the wrap has magnitude 2^(-s).
# For a root branch R, put K_l = ||V^l|| / |gamma|^(l/n).
# Compute the worst-wrap lower bound from the geometric mean of the K_l,
# including the common |gamma|^(1/(3n)) root prefactor.
for h in range(1, 7):
    n = 3**h
    prefix = [0]
    for i in range(n-1):
        m, cost = i+1, 3
        while m % 3 == 0:
            m //= 3
            cost *= 3
        prefix.append(prefix[-1] + cost)
    assert prefix[-1] == 2*h*n
    # The cheapest nonwrapping window is the prefix: at each scale
    # it contains the minimum possible count of multiples of 3^k.
    # A wrapping window has two prefix costs (reflection at the wrap).
    cross = [0] + [min(prefix[i]+prefix[l-1-i] for i in range(l))
                   for l in range(1,n)]
    thresholds = [prefix[l]-cross[l] for l in range(1,n)]
    # The piecewise-linear convex objective has slope, times n,
    # (n-1)/2 - 1/3 - #{l: s < threshold_l}.
    def log2_amplification(s):
        rho_cost = 2*h + Fraction(s,n)
        best = sum(min(prefix[l], s+cross[l]) for l in range(1,n))
        return rho_cost*(Fraction(n-1,2)-Fraction(1,3)) - Fraction(best,n)
    s_opt = sorted(thresholds,reverse=True)[(n-1)//2-1]
    near = {0, s_opt, s_opt-1, s_opt+1, 3*n}
    opt = log2_amplification(s_opt)
    assert all(opt <= log2_amplification(s) for s in near)
    print("n", n, "minimizing wrap exponent", s_opt,
          "worst-wrap log2 amplification", opt,
          "natural-wrap log2 amplification", log2_amplification(3*n))
```
