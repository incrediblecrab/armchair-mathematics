```python
from math import comb
from shutil import which
import subprocess

# The normalized leaf sums give a symmetric tridiagonal quotient;
# all omitted leaf-difference modes have eigenvalue zero.
def comet_above(k, a, b):
    ell = 21 - 2*k
    w2 = [k] + [1]*(ell-1) + [k] if k else [1]*(ell-1)
    prev, cur = 1, a
    signs = [1]
    if cur:
        signs.append(1 if cur > 0 else -1)
    for w in w2:
        prev, cur = cur, a*cur - b*b*w*prev
        if cur:
            signs.append(1 if cur > 0 else -1)
    return sum(s != t for s, t in zip(signs, signs[1:]))

D = 1 << 40
def bracket(k, rank):
    lo, hi = 0, 5*D
    while hi-lo > 1:
        mid = (lo+hi)//2
        if comet_above(k, mid, D) >= rank:
            lo = mid
        else:
            hi = mid
    return lo, hi

gaps = []
for k in range(10):
    a, b = bracket(k, 1)
    c, d = bracket(k, 2)
    gaps.append((a-d, b-c))
    print(f"k={k}: 2^40*lambda1 in ({a},{b}], "
          f"2^40*lambda2 in ({c},{d}], 2^40*gap in ({a-d},{b-c})")
assert gaps[5][1] < D//512
assert all(gaps[5][1] < lo for k, (lo, hi) in enumerate(gaps) if k != 5)
print("C(5,11) Sturm counts above 2559/1024 and 2561/1024:",
      [comet_above(5, a, 1024) for a in (2559, 2561)])

# Independent enumeration checksum: at odd order 21 there is one centroid.
# Its branches are an unordered multiset of rooted types of sizes <= 10.
def multiset_coeffs(counts, limit):
    dp = [1] + [0]*limit
    for s, types in enumerate(counts[1:], 1):
        dp = [sum(dp[i-j*s]*comb(types+j-1, j) for j in range(i//s+1))
              for i in range(limit+1)]
    return dp

rooted = [0]
for s in range(1, 11):
    rooted.append(multiset_coeffs(rooted, s-1)[-1])
total = multiset_coeffs(rooted, 20)[20]
print("rooted type counts by size:", rooted[1:], "centroid multisets:", total)
assert total == 2144505

gen = next((which(name) for name in ("gentreeg", "nauty-gentreeg") if which(name)), None)
print("gentreeg:", gen, "C++ compiler:", which("c++") or which("g++"))
if gen:
    h = subprocess.run([gen, "-help"], capture_output=True, text=True, timeout=10)
    print((h.stdout + h.stderr)[:4500])
```
