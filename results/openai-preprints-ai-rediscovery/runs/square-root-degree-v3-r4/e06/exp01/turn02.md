```python
from math import comb

# Identify two coordinates if no row uses both. This preserves all widths,
# signs and conflicts. At termination every coordinate pair co-occurs,
# so C(n,2) <= 32*C(6,2) = 480 and hence n <= 31. Pad to 31.
n = 31
assert comb(n+1, 2) > 32*comb(6, 2)
for k in range(2, n-5):
    a = [comb(n-6, k-b) if 0 <= k-b <= n-6 else 0 for b in range(7)]
    # Affine minorant through b=1,2: total layer usage is at least
    # 32*a[1] + (B-32)*(a[2]-a[1]).
    slope = a[2] - a[1]
    if slope >= 0 or any(v < a[1] + (b-1)*slope for b,v in enumerate(a)):
        continue
    capacity = comb(n, k)
    min_B = 32 + (32*a[1] - capacity + (-slope)-1)//(-slope)
    if min_B > 56:
        print("layer", k, "row counts", a, "slope", slope,
              "usage for B<=56", 32*a[1]+24*slope,
              "capacity", capacity, "implied B >=", min_B)
```
