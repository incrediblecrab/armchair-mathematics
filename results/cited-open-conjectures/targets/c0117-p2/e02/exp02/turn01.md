```python
from math import comb, factorial

def partitions(s, cap):
    if s == 0:
        yield ()
    else:
        for a in range(min(s, cap), 0, -1):
            for tail in partitions(s - a, a):
                yield (a,) + tail

def hook_row(s):
    row = [0] * (s + 1)
    fact = factorial(s)
    for shape in partitions(s, s):
        below = [0] * shape[0]
        hooks = 1
        for width in reversed(shape):
            for col in range(width):
                hooks *= width - col + below[col]
                below[col] += 1
        dim, rem = divmod(fact, hooks)
        assert rem == 0
        row[shape[0]] += dim * dim
    assert sum(row) == fact
    return row

short = {s: hook_row(s) for s in range(17, 37)}

# Kauers-Wang (2), solved for P_{s+1,k} from right to left.
# Absent in-range keys are errors, not assumed zeros.
sector = {1: {1: 1}}
for s in range(1, 154):
    old = sector[s]
    new = {s + 1: 1}
    for k in range(s, (s + 1) // 2 - 1, -1):
        assert 2 * k >= s
        neighbor = 0 if k == s else old[k + 1]
        num = (s + 1)**2 * (old[k] + neighbor) - (s + k + 1) * new[k + 1]
        new[k], rem = divmod(num, s - k + 1)
        assert rem == 0 and new[k] > 0
    sector[s + 1] = new

for s, row in short.items():
    assert all(row[k] == v for k, v in sector[s].items())

def product(a, s, d):
    return sum(v * sector[s][d - i] for i, v in enumerate(short[a])
               if v and 1 <= d - i <= s)

def sides(m, n, h):
    return product(m - 1, n + 1, n + h), product(m, n, n + h)

counts = [0, 0, 0]  # positive, zero, negative Newton coefficients
best = {}
failures = []
for h in range(-2, 3):
    for m in range(18, 37):
        r = m - h
        base = 2 * r
        values = []
        for n in range(base, 4 * r + 1):
            L, R = sides(m, n, h)
            values.append(L - R)
            if L < R:
                print("COUNTEREXAMPLE (m,n,d,L,R,D):", m, n, n+h, L, R, L-R)
        L, R = sides(m, base, h)
        entry = (L - R, m, base, base + h, L, R)
        if h not in best or entry < best[h]:
            best[h] = entry

        c = []
        while values:
            c.append(values[0])
            values = [b - a for a, b in zip(values, values[1:])]
        # Only H_r(n+1)-H_r(n) contributes at degree 2r-1.
        assert c[-1] == 0 and c[-2] == factorial(2*r) // factorial(r)
        L, R = sides(m, 4*r + 1, h)
        assert L - R == sum(comb(2*r + 1, k) * v for k, v in enumerate(c))
        for v in c:
            counts[0 if v > 0 else 1 if v == 0 else 2] += 1
        if min(c) < 0:
            failures.append((m, h, [k for k, v in enumerate(c) if v < 0]))

print("rays:", 19 * 5, "Newton coefficients (+,0,-):", counts)
print("rays requiring root isolation (m,h,negative orders):", failures)
for h, (D, m, n, d, L, R) in sorted(best.items()):
    print("h, minimum base D, m,n,d:", h, D, m, n, d)
D, m, n, d, L, R = min(best.values())
print("smallest base difference (m,n,d,L,R,D):", m, n, d, L, R, D)
```
