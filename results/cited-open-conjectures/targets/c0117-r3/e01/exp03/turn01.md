```python
from math import factorial, prod

R = 16
S = 6 * R + 2
fac = [factorial(i) for i in range(S + 1)]

def partitions(a, cap):
    if a == 0:
        yield ()
    else:
        for j in range(min(a, cap), 0, -1):
            for rest in partitions(a - j, j):
                yield (j,) + rest

# H[s][a] sums (f^lambda)^2 for lambda=(s-a,mu).
# Hooks in mu are unchanged by placing a new first row above it.
H = [[0] * (R + 1) for _ in range(S + 1)]
for a in range(R + 1):
    for mu in partitions(a, a):
        width = mu[0] if mu else 0
        heights = [sum(row >= j for row in mu) for j in range(1, width + 1)]
        tail_hooks = prod(row - j + heights[j-1] - i
                          for i, row in enumerate(mu)
                          for j in range(1, row + 1))
        for s in range(a + width, S + 1):  # enforce admissibility before squaring
            w = s - a
            first_hooks = fac[w - width] * prod(
                w - j + 1 + h for j, h in enumerate(heights, 1))
            dim, rem = divmod(fac[s], tail_hooks * first_hooks)
            assert rem == 0
            H[s][a] += dim * dim

assert H[6][:6] == [1, 25, 181, 381, 131, 1]
assert all(sum(H[s]) == fac[s] for s in range(R + 2))

def C(r, s, t):
    return sum(H[s][a] * H[t][r-a] for a in range(r + 1))

witness = None
def D(r, m, n):
    global witness
    left, right = C(r, m-1, n+1), C(r, m, n)
    v = left - right
    if v < 0:
        item = (m, n, m+n-r, v, r, left, right)
        if witness is None or item < witness:
            witness = item
    return v

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

def signs(values):
    return (sum(v < 0 for v in values), values.count(0), sum(v > 0 for v in values))

totals = [[0, 0, 0] for _ in range(3)]
print("r | direct values (-,0,+) | edge Newton (-,0,+) | stable Newton (-,0,+)")
for r in range(2, R + 1):
    L = 2*r
    direct = [D(r, m, n) for m in range(2, L) for n in range(m, L)]

    edge = []
    bad_edge = []
    for m in range(2, L + 1):
        col = newton([D(r, m, L+j) for j in range(L + 1)])
        # Only a=0 could contribute degree 2r in n, and its leading terms cancel.
        assert col[L] == 0
        edge.extend(col[:L])
        bad_edge.extend((m, j, v) for j, v in enumerate(col) if v < 0)

    rows = []
    for u in range(L + 1):
        m = L + 1 + u
        rows.append(newton([D(r, m, m+g) for g in range(L + 1)]))
    stable = []
    bad_stable = []
    for j in range(L + 1):
        for i, v in enumerate(newton([row[j] for row in rows])):
            if i + j >= L:
                assert v == 0  # shift difference cancels total degree 2r
            else:
                stable.append(v)
                if v < 0:
                    bad_stable.append((i, j, v))

    counts = [signs(vals) for vals in (direct, edge, stable)]
    print(r, *counts, sep=" | ")
    for acc, triple in zip(totals, counts):
        for k, v in enumerate(triple):
            acc[k] += v
    if bad_edge or bad_stable:
        print("  first negative basis entries (not witnesses):",
              "edge (m,j,value)", bad_edge[:2], "stable (i,j,value)", bad_stable[:2])
    if r in (2, R):
        m = n = L
        left, right = C(r, m-1, n+1), C(r, m, n)
        print("  threshold example (m,n,degree,left,right,D):",
              (m, n, m+n-r, left, right, left-right))

print("Totals (direct, edge, stable):", totals)
print("Actual negative witness (m,n,degree,D,r,left,right):", witness)
if witness is not None:
    m, n, _, _, r, _, _ = witness
    for s, t in ((m-1, n+1), (m, n)):
        print("  deficit-split summands for", (s, t),
              [H[s][a] * H[t][r-a] for a in range(r + 1)])
```
