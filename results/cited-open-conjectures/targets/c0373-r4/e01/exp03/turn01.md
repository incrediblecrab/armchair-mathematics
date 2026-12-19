```python
from functools import cache
from math import comb, factorial, prod

@cache
def partitions(j, cap):
    if j == 0:
        return ((),)
    return tuple((h,) + tail
                 for h in range(min(j, cap), 0, -1)
                 for tail in partitions(j - h, h))

def dimension(shape):
    cols = [sum(a > c for a in shape) for c in range(shape[0])]
    hooks = prod(a - c + cols[c] - i - 1
                 for i, a in enumerate(shape) for c in range(a))
    f, rem = divmod(factorial(sum(shape)), hooks)
    assert rem == 0
    return f

@cache
def hook_count(n, j):
    if not 0 <= j < n:
        return 0
    return sum(dimension((n - j,) + mu) ** 2
               for mu in partitions(j, min(j, n - j)))

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return out

# On n >= 2j the hook dimension of each shape (n-j,mu) has
# degree j, so 2j+1 samples determine the sum of squares.
J = 16
coeff = {}
for j in range(1, J + 1):
    c = newton([hook_count(2*j + t, j) for t in range(2*j + 2)])
    assert c[-1] == 0 and c[-2] > 0
    coeff[j] = c[:-1]

def B(n, j):
    if j == 0:
        return 1
    if n < 2*j:
        return hook_count(n, j)
    return sum(a * comb(n - 2*j, i) for i, a in enumerate(coeff[j]))

@cache
def levels(n):
    v = [B(n, j) for j in range(J + 1)]
    if n <= J + 1:
        assert sum(v) == factorial(n)
    out = [v]
    for _ in range(4):
        v = [v[i]**2 - (v[i-1] if i else 0)*v[i+1]
             for i in range(len(v) - 1)]
        out.append(v)
    return out

def Q(n, d, r):
    return levels(n)[r][d]

negative = []
for r in (2, 3, 4):
    signs = [0, 0, 0]  # positive, zero, negative
    failures = []
    finite = []
    smallest = None
    for d in range(1, 13):
        A = 2*(d + r)
        D = (2**(r + 1))*d  # degree bound: squaring doubles it,
                             # and the neighboring degrees sum to the same bound
        for n in range(d + 1, A):
            q = Q(n, d, r)
            finite.append(q)
            if q < 0:
                negative.append((n, d, r))
        values = [Q(n, d, r) for n in range(A, A + D + 2)]
        negative.extend((A + t, d, r) for t, q in enumerate(values) if q < 0)
        c = newton(values)
        assert c.pop() == 0
        for i, a in enumerate(c):
            signs[0 if a > 0 else 1 if a == 0 else 2] += 1
            if smallest is None or a < smallest[0]:
                smallest = (a, d, i)
        bad = [i for i, a in enumerate(c) if a < 0]
        if bad:
            failures.append((d, len(bad), bad[0], bad[-1]))
    print("order", r, "Newton signs (+,0,-)", signs,
          "minimum (value,d,difference order)", smallest,
          "uncertified (d,count,first,last)", failures)
    print("below ray: cases", len(finite), "minimum", min(finite),
          "zeros", finite.count(0), "negative", sum(q < 0 for q in finite),
          "Q at ray start for d=1:", Q(2*(1+r), 1, r))

if negative:
    n, d, r = min(negative)
    v = [hook_count(n, j) for j in range(d-r, d+r+1)]
    print("witness (n,k,d,r)", (n, n-d, d, r), "counts in increasing defect:", v)
    for s in range(1, r+1):
        v = [b*b-a*c for a, b, c in zip(v, v[1:], v[2:])]
        print("L order", s, v)
    assert v == [Q(n, d, r)] and v[0] < 0
```
