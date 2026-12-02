```python
from math import comb, factorial, prod
from collections import Counter

def partitions(r, cap):
    if r == 0:
        yield ()
    else:
        for a in range(min(r, cap), 0, -1):
            for rest in partitions(r-a, a):
                yield (a,) + rest

def hook_product(shape):
    return prod(w-j + sum(v >= j for v in shape[i+1:]) + 1
                for i, w in enumerate(shape) for j in range(1, w+1))

# b[s][r] from squared hook-length dimensions, retaining only valid shapes.
b = [[0]*17 for _ in range(66)]
for r in range(17):
    for mu in partitions(r, r):
        width = mu[0] if mu else 0
        heights = [sum(v >= j for v in mu) for j in range(1, width+1)]
        tail_hooks = hook_product(mu)
        for s in range(max(2, r+width), 66):
            w = s-r
            top_hooks = factorial(w-width) * prod(w-j+h+1 for j, h in enumerate(heights, 1))
            dim, rem = divmod(factorial(s), tail_hooks * top_hooks)
            assert rem == 0
            b[s][r] += dim**2

for s in range(2, 18):  # Complete rows at these sizes.
    assert sum(b[s]) == factorial(s)
    assert b[s][s-1] == 1
    assert b[s][s-1] + b[s][s-2] == comb(2*s, s)//(s+1)

def D(t, m, n):
    return sum(b[m-1][r]*b[n+1][t-r] - b[m][r]*b[n][t-r] for r in range(t+1))

def verify_negative(t, m, n, value):
    def direct_b(s, r):
        w = s-r
        return sum((factorial(s)//hook_product((w,)+mu))**2
                   for mu in partitions(r, r) if w >= 1 and (not mu or mu[0] <= w))
    plus = sum(direct_b(m-1,r)*direct_b(n+1,t-r) for r in range(t+1))
    minus = sum(direct_b(m,r)*direct_b(n,t-r) for r in range(t+1))
    assert plus-minus == value < 0
    print("NEGATIVE (t,m,n,degree,plus,minus,D):", (t,m,n,m+n-t,plus,minus,value))
    raise SystemExit

finite = Counter()
zeros_by_degree = Counter()
newton = Counter()
families = shifted = max_shift = 0
min_positive = min_newton = None

for t in range(2, 17):
    for m in range(3, 2*t+1):
        families += 1
        for n in range(m, 2*t):
            v = D(t,m,n)
            if v < 0:
                verify_negative(t,m,n,v)
            finite["positive" if v else "zero"] += 1
            if v:
                item = (v,t,m,n,m+n-t)
                min_positive = item if min_positive is None else min(item,min_positive)
            else:
                zeros_by_degree[m+n-t] += 1

        # Exact Newton interpolation at n=2t, including the vanishing order 2t.
        row = [D(t,m,n) for n in range(2*t, 4*t+1)]
        c = []
        while row:
            c.append(row[0])
            row = [y-x for x,y in zip(row,row[1:])]
        assert c.pop() == 0 and c[-1] == factorial(2*t)//factorial(t)
        for i, v in enumerate(c):
            newton[(v>0)-(v<0)] += 1
            item = (v,t,m,i)
            min_newton = item if min_newton is None else min(item,min_newton)

        # If needed, inspect individual integers and translate the Newton basis
        # until its coefficients certify the entire remaining half-line.
        n = 2*t
        while min(c) < 0:
            if c[0] < 0:
                verify_negative(t,m,n,c[0])
            c = [x+y for x,y in zip(c,c[1:])] + c[-1:]
            n += 1
        shifted += (n > 2*t)
        max_shift = max(max_shift,n-2*t)

print("families:",families,"direct finite signs:",dict(finite))
print("finite zeros by degree:",sorted(zeros_by_degree.items()))
print("least positive finite (value,t,m,n,degree):",min_positive)
print("Newton coefficients at 2t by sign:",dict(newton))
print("least Newton coefficient (value,t,m,order):",min_newton)
print("families requiring translation:",shifted,"largest translation:",max_shift)
```
