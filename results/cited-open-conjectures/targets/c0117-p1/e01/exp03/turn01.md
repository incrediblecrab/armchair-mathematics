```python
from collections import Counter
from functools import cache
from math import factorial, prod

def partitions(total, cap):
    if total == 0:
        yield ()
    for first in range(min(total, cap), 0, -1):
        for rest in partitions(total - first, first):
            yield (first,) + rest

tails = [list(partitions(j, j)) for j in range(13)]

@cache
def A(s, j):
    k = s - j
    if k < 1:
        return 0
    count = 0
    for mu in tails[j]:
        if mu and mu[0] > k:
            continue
        shape = (k,) + mu
        hooks = prod(width - c + sum(w > c for w in shape[i+1:])
                     for i, width in enumerate(shape) for c in range(width))
        f, rem = divmod(factorial(s), hooks)
        assert rem == 0
        count += f * f
    return count

def products(m, n, r):
    return (sum(A(m-1, j) * A(n+1, r-j) for j in range(r+1)),
            sum(A(m, j) * A(n, r-j) for j in range(r+1)))

def F(m, n, r):
    left, right = products(m, n, r)
    return left - right

assert all(sum(A(s, j) for j in range(s)) == factorial(s) for s in range(1, 14))
assert F(3, 4, 3) == 40

prefix, differences = Counter(), Counter()
certified = 0
failed_rays, witnesses, unexpected_zeros = [], [], []
min_difference = min_positive_prefix = None
for r in range(2, 13):
    for m in range(2, 31):
        N = max(m, 2*r - 1)
        for n in range(m, N):
            d = m + n - r
            v = F(m, n, r)
            prefix[(v > 0) - (v < 0)] += 1
            if v < 0:
                witnesses.append((m, n, d, *products(m, n, r), v))
            elif v == 0 and d > 2:
                unexpected_zeros.append((m, n, d))
            elif v > 0:
                item = (v, m, n, d)
                if min_positive_prefix is None or item < min_positive_prefix:
                    min_positive_prefix = item

        # The extra sample checks the predicted vanishing difference of order 2r.
        row = [F(m, n, r) for n in range(N, N + 2*r + 1)]
        coeff = []
        while row:
            coeff.append(row[0])
            row = [b-a for a, b in zip(row, row[1:])]
        assert coeff.pop() == 0
        assert coeff[-1] == factorial(2*r) // factorial(r)
        for k, v in enumerate(coeff):
            differences[(v > 0) - (v < 0)] += 1
            item = (v, m, r, N, k)
            if min_difference is None or item < min_difference:
                min_difference = item
        if min(coeff) >= 0:
            certified += 1
        else:
            failed_rays.append((m, r, N, min(coeff)))
        if (m, r) == (2, 2):
            print("Example Newton coefficients at N =", N, ":", coeff)

print("Certified rays:", certified, "of", 29*11)
print("Signs of Newton coefficients (-1,0,+1):", [differences[i] for i in (-1,0,1)])
print("Minimum Newton coefficient (value,m,r,N,order):", min_difference)
print("Prefix signs (-1,0,+1):", [prefix[i] for i in (-1,0,1)])
print("Smallest positive prefix entry (value,m,n,d):", min_positive_prefix)
print("Prefix zeros at degree >2:", unexpected_zeros)
print("Prefix witnesses (m,n,d,left,right,difference):", witnesses[:10])
print("Rays requiring root isolation:", failed_rays)
```
