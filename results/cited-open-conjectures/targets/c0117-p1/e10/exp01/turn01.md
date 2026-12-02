```python
from fractions import Fraction as F
from math import comb, factorial

def ceil_log(base, x):
    lo, hi = -1, x.bit_length()
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if base**mid >= x:
            hi = mid
        else:
            lo = mid
    return hi

# a=1/sqrt(2k); all angle offsets belong to [0,a/8].
# In the split box at least 2k^2/9 pairs have separation >=15a/8.
chord_factor = 1 - F(17, 32)**2 / 6
assert chord_factor > F(9, 10)
near_loss_max = F(1, 2) * F(1, 8)**2
split_loss_min = F(2, 9) * F(1, 2) * (F(9, 10) * F(15, 8))**2
split_loss_max = F(1, 2) * F(9, 8)**2
assert near_loss_max < F(1, 8)
assert F(1, 4) < split_loss_min <= split_loss_max < F(3, 4)
print("bounds on (k^2-X)/k: near upper, split lower/upper:",
      near_loss_max, split_loss_min, split_loss_max)

# Use the common Weyl probability lower bound 1/J=(2k)^(-4k^2).
# Compute integer block growth factors so no floating logarithms are needed.
print("k  floor((uv/q)^k)  floor((u/w)^k)  T  N")
rows = {}
for k in range(2, 17):
    w = (k - 1)**2
    q = k*k*w
    u, v = k*k - F(k, 8), k*k - F(3*k, 4)
    J = (2*k)**(4*k*k)
    r = (u*v/q)**k
    g = (u/w)**k
    hbase, gbase = int(r), int(g)
    assert hbase >= 3 and gbase >= 6
    htarget = 128*k*k*J*J
    T = 1 + k*ceil_log(hbase, htarget)
    gtarget = J*(1 + w + factorial(T-1))
    N = k*ceil_log(gbase, gtarget)
    assert hbase**((T-1)//k-1) < htarget <= hbase**((T-1)//k)
    assert gbase**(N//k-1) < gtarget <= gbase**(N//k)
    assert not rows or T > rows[k-1][0]
    rows[k] = (T, N)
    print(k, hbase, gbase, T, N)

# Full D, not a split residual, at the k=2 certified cutoff, on the diagonal.
# Exactly two LIS lengths in the convolution for degree 3: (1,2),(2,1).
def catalan(n):
    return comb(2*n, n)//(n+1)

n = rows[2][1]
left = (catalan(n-1)-1) + (catalan(n+1)-1)
right = 2*(catalan(n)-1)
ratio = F(left-right, catalan(n-1))
assert ratio == F(9*n*n-9*n+6, (n+1)*(n+2)) and ratio > 0
print("exact full D / Catalan(n-1) at (m,n,d) =", (n,n,3), ":", ratio)
```
