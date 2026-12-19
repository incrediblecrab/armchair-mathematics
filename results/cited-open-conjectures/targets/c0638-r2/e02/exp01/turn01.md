```python
from math import comb, factorial, isqrt, prod
import sys

sys.set_int_max_str_digits(0)

def center(n):
    return 2*n - 1 - isqrt(2*n*n)  # sqrt(2)*n is never integral

def coefficient_mass(n, j):
    assert 1 <= j <= n and n < 2*j + 2
    r = n - j
    B = comb(n, j)**2 * factorial(r)
    term = total = B
    for i in range(r):
        a = 2*(j+i)
        num = term * (r-i) * a * (a+1)
        den = (j+i+1)**2 * (i+1) * (2*j+i)
        term, rem = divmod(num, den)
        assert rem == 0
        total += -term if i % 2 == 0 else term
    return total, B

def tails(s, cap):
    if s == 0:
        yield ()
    else:
        for a in range(min(s, cap), 0, -1):
            for t in tails(s-a, a):
                yield (a,) + t

def hook_mass(n, j):
    F = factorial(n)
    total = 0
    for tail in tails(n-j, j):
        shape = (j,) + tail
        heights = [sum(a > c for a in shape) for c in range(j)]
        hooks = prod(a-c + heights[c]-row-1
                     for row, a in enumerate(shape) for c in range(a))
        f, rem = divmod(F, hooks)
        assert rem == 0
        total += f*f
    return total

dense = 2048
sizes = list(range(4, dense+1)) + [4096, 8192, 10000, 16384, 32768, 65536]
show = {12, 51, 128, 256, 512, 1024, 2048, *sizes[dense-3:]}
scale = 10**15
best = prev = None
positive = small_positive = checked_hook = above_limit = 0
nondecreases = []
print("n=1: center outside support; n=2,3: center=1, minor=1")
print("Columns: n k floor(10^15*(R-1)) floor(10^15*n*(R-1)) floor(10^15*P_center/B_center)")
for n in sizes:
    k = center(n)
    masses = []
    for j in (k-1, k, k+1):
        if n < 2*j+2:
            p, B = coefficient_mass(n, j)
            if n <= 24 or n in (51, 64):
                assert p == hook_mass(n, j)
                checked_hook += 1
        else:
            p = hook_mass(n, j)
            B = comb(n, j)**2 * factorial(n-j)
        assert p > 0
        masses.append(p)
        if j == k:
            Bk = B
    left, mid, right = masses
    y = left*right
    d = mid*mid - y
    if d <= 0:
        print("NONPOSITIVE: n,k,left,mid,right,minor =", n, k, left, mid, right, d, flush=True)
    positive += d > 0
    small_positive += n < 128 and d > 0
    z = n*d - 3*y
    above_limit += z > 0 and z*z > 8*y*y
    if best is None or d*best[3] < best[2]*y:
        best = n, k, d, y
    if prev is not None and d*prev[2] >= prev[1]*y:
        nondecreases.append((prev[0], n))
    prev = n, d, y
    if n in show:
        print(n, k, scale*d//y, scale*n*d//y, scale*mid//Bk, flush=True)
    if n == 51:
        print("Exact certificate at n=51 (left,mid,right,minor):", left, mid, right, d)

n, k, d, y = best
print("Positive minors / interior triples:", positive, len(sizes))
print("Positive interior minors for 4 <= n < 128:", small_positive, "/ 124")
print("Independent hook-sum agreements:", checked_hook)
print("Smallest sampled R: n,k,floor(10^15*(R-1)) =", n, k, scale*d//y)
print("Samples with n*(R-1) > 3+2*sqrt(2), by integer comparison:", above_limit)
print("R nondecreases between successive samples:", len(nondecreases), "first ten:", nondecreases[:10])
```
