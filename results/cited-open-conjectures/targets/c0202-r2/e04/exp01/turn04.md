```python
from bisect import bisect_left
from math import gcd

def gray(r):
    return r ^ (r >> 1)

def rank(x):
    r = 0
    while x:
        r ^= x
        x >>= 1
    return r

def rotations(x, n):
    for _ in range(n):
        yield x
        x = ((x << 1) & ((1 << n) - 1)) | (x >> (n - 1))

# Certify the SAT positive control, including both constants in H.
n = 9
x, z = (int(w, 2) for w in ("001001001", "011011011"))
def C(w):
    return min(map(rank, rotations(w, n)))
firsts = sorted({C(w) for w in range(1 << n)})
def H(T):
    return len(firsts) - bisect_left(firsts, T)

r, t = rank(x), rank(z)
assert C(x) == r < t == C(z)
lo, hi = r + 1, t
while lo < hi:
    mid = (lo + hi) // 2
    if H(mid + 1) < H(r + 1):
        hi = mid
    else:
        lo = mid + 1
s = lo
assert C(gray(s)) == s and H(r + 1) == H(s) == H(s + 1) + 1
ds = [(x ^ y).bit_count() for y in rotations(gray(s), n)]
print("Periodic control:", dict(x=f"{x:09b}", successor=f"{gray(s):09b}",
      r=r, s=s, t=t, H_r1=H(r+1), H_s=H(s), H_s1=H(s+1),
      period=len(set(rotations(x,n))), min_distance=min(ds)))

# Independently count how many outgoing comparisons have a primitive
# predecessor. Subtract the last word only when it is itself primitive.
for n, last in [(38,109951162777),(40,439804651110),(41,733007751850)]:
    exact = {}
    for d in range(1,n+1):
        if n % d == 0:
            exact[d] = (1 << d) - sum(v for e,v in exact.items() if d%e == 0)
    D = sum(1 << gcd(n,j) for j in range(n)) // n - 2
    last_period = len(set(rotations(gray(last),n)))
    assert exact[n] % n == 0
    print("n", n, "D", D, "all_edges", D-1, "last_period", last_period,
          "primitive_predecessor_edges", exact[n]//n - int(last_period == n))
```
