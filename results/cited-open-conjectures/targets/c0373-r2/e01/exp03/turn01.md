```python
from math import comb, factorial, prod

def partitions(s, cap):
    if s == 0:
        yield ()
    else:
        for h in range(min(s, cap), 0, -1):
            for rest in partitions(s - h, h):
                yield (h,) + rest

parts = [list(partitions(j, j)) for j in range(14)]

def hook_count(n, j):
    if not 0 <= j < n:
        return 0
    total = 0
    for mu in parts[j]:
        if mu and mu[0] > n - j:
            continue
        shape = (n - j,) + mu
        hooks = prod(width - c + sum(w > c for w in shape[r + 1:])
                     for r, width in enumerate(shape) for c in range(width))
        dim, rem = divmod(factorial(n), hooks)
        assert rem == 0
        total += dim * dim
    return total

def differences(values):
    while values:
        yield values[0]
        values = [b - a for a, b in zip(values, values[1:])]

bases = [max(1, 2*j) for j in range(14)]
coeff = [list(differences([hook_count(n, j) for n in range(b, b + 2*j + 1)]))
         for j, b in enumerate(bases)]

def count(n, j):
    b = bases[j]
    if n < b:
        return hook_count(n, j)
    return sum(c * comb(n - b, r) for r, c in enumerate(coeff[j]))

for j, b in enumerate(bases):
    n = b + 2*j + 1
    assert count(n, j) == hook_count(n, j)

pairs = [(d, t) for t in range(2, 6) for d in range(2, 9)]
degree = {(d, t): (2 << t)*d for d, t in pairs}
tails = {p: [] for p in pairs}
# Each tally is [negative, zero, positive].
signs = {label: [0, 0, 0] for label in ("below polynomial range", "finite scan", "Newton coefficients")}
first_negative = None
previous = {}
nonincreases = []
anchor = 2048

for n in range(1, anchor + max(degree.values()) + 2):
    raw = [count(n, j) for j in range(14)]
    row = raw
    for t in range(1, 6):
        row = [a*a - (row[j-1] if j else 0)*row[j+1]
               for j, a in enumerate(row[:-1])]
        if t < 2:
            continue
        for d in range(2, min(8, n-1) + 1):
            p = d, t
            v = row[d]
            start = 2*(d+t)
            if n <= anchor:
                label = "finite scan" if n >= start else "below polynomial range"
                signs[label][1 + (v > 0) - (v < 0)] += 1
                if n >= start:
                    if p in previous and v <= previous[p]:
                        nonincreases.append((n, d, t))
                    previous[p] = v
            if anchor <= n <= anchor + degree[p] + 1:
                tails[p].append(v)
            if v < 0 and first_negative is None:
                stencil = [raw[j] if j >= 0 else 0 for j in range(d-t, d+t+1)]
                layers = [stencil]
                for _ in range(t):
                    s = layers[-1]
                    layers.append([b*b - a*c for a, b, c in zip(s, s[1:], s[2:])])
                assert layers[-1] == [v]
                first_negative = (n, n-d, d, t, layers)
            if (n, d, t) == (8, 2, 2):
                print("Example: n=8,d=2,t=2; inputs in increasing defect:", raw[:5], "F:", v)

for p in pairs:
    cs = list(differences(tails[p]))
    assert len(cs) == degree[p] + 2 and cs.pop() == 0
    for c in cs:
        signs["Newton coefficients"][1 + (c > 0) - (c < 0)] += 1
    if min(cs) <= 0:
        print("Nonpositive Newton orders for (d,t) =", p,
              [(r, (c > 0) - (c < 0)) for r, c in enumerate(cs) if c <= 0])

print("Signs [negative, zero, positive]:", signs)
print("Nonincreasing finite-scan steps:", len(nonincreases), "first:", nonincreases[:1])
print("First negative (n,k,d,t, successive exact stencils):", first_negative)
```
