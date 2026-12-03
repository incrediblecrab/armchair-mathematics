```python
import numpy as np
from fractions import Fraction

# A period 2^ell leaves n low bits factored for every high spectral mode.
# Up to a common shift and an error in [-4n,0], the low log2 frame
# eigenvalue at mask A is -sum(w[j] for j in A), with the integer w below.
# Condition on the first d bits: the remaining window estimate is then
# independent of the high eigenvalue, even for arbitrarily unequal activities.
def window_test(n, ell, d, width):
    k = n + ell
    w = [2*(k-j)*(1 << j) for j in range(n)]
    W = width + 4*n
    sums = np.array([0], dtype=np.int64)
    for v in w[d:]:
        sums = np.concatenate((sums, sums+v))
    sums.sort()
    counts = np.searchsorted(sums, sums+W, side="right") - np.arange(len(sums))
    peak = int(counts.max())

    # After conditioning on unselected bits, distinct selected subset sums
    # differ by more than W: use the largest differing selected bit.
    selected_sum, count = 0, 0
    for v in w[d:]:
        if v > W + selected_sum:
            selected_sum += v
            count += 1
    assert peak*(1 << count) <= len(sums)

    # Uniform analytic alternative: take every other bit up to n-2.
    # Their weights at least double; this bound needs no subset enumeration.
    j0 = next((j for j in range(d,n-1) if w[j] > W), n)
    alt = w[j0:n-1:2]
    assert all(v >= 2*u for u,v in zip(alt,alt[1:]))
    assert peak*(1 << len(alt)) <= len(sums)
    return Fraction(peak,len(sums)), Fraction(1,1 << max(count,len(alt)))

print("n ell | maximum fair-mask mass / certificate: prefix window; sparse-update scale")
for n in (10,14,18):
    for ell in (0,7,1000):
        k, d = n+ell, 2
        prefix = sum(2*(k-j)*(1 << j)+4 for j in range(d)) + 2*k
        m = 1 << (n//3)
        # m log2(eN/m) is the scale of the low-block Vandermonde loss
        # for m exceptional roots; the N here includes the high bits.
        sparse = 8*m*(k-(m.bit_length()-1)+2)
        print(n,ell,"|",window_test(n,ell,d,prefix),window_test(n,ell,d,sparse))
```
