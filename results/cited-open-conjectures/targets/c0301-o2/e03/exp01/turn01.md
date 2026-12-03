```python
N, n, k, M = 66, 4, 7, 22
seeds = [(2, 2, 1, 1, 1), (2, 1, 2, 1, 1)]

# Every partial frequency assignment injects into unrestricted arrays
# by filling unvisited cells with zero. This bounds every coefficient.
free = [1] + [0] * N
for i in range(1, N + 1):
    for _ in range(3 if i % 2 else 4):
        for w in range(i, N + 1):
            free[w] += free[w - i]
bits = max(free).bit_length()
mask = (1 << bits) - 1

def array_series(b):
    boundary = (b[0], b[1], 0, b[2], 0, b[3], b[4])
    # Each polynomial stores coefficient w in digit N-w, so a right
    # shift multiplies by a power of q and truncates in one operation.
    states = {((0,) * 6, 0): 1 << (bits * N)}
    for t in range((N + 6) // 2 + 1):
        for j in range(7):
            i = 2 * t - j  # c = j+1
            out = {}
            for (front, incoming), poly in states.items():
                base = 0 if i < -1 else incoming
                if 1 <= i <= N:
                    lo, hi = 0, k - base
                else:
                    lo = hi = boundary[j] if i in (-1, 0) else 0
                for f in range(lo, min(hi, k - base) + 1):
                    p = poly >> (bits * max(i, 0) * f)
                    if not p:
                        break
                    h = base + f
                    if j < 6:
                        # Keep new row j for the next diagonal; both old
                        # and new row j are predecessors of the next cell.
                        key = (front[:j] + (h,) + front[j+1:], max(front[j], h))
                    else:
                        key = (front, 0)
                    out[key] = out.get(key, 0) + p
            states = out
    total = sum(states.values())
    a = [(total >> (bits * (N - w))) & mask for w in range(N + 1)]
    assert a[0] == 1 and all(x <= y for x, y in zip(a, free))
    return a

def euler(a):
    g, e = [0] * (N + 1), [0] * (N + 1)
    for m in range(1, N + 1):
        g[m] = m*a[m] - sum(g[j]*a[m-j] for j in range(1, m))
        v = g[m] - sum(d*e[d] for d in range(1, m) if m % d == 0)
        e[m], rem = divmod(v, m)
        assert rem == 0
    return e

def product(b):
    lam = [sum(b[i:]) for i in range(n + 1)]
    args = []
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            args.extend((lam[i]-lam[j]-i+j, lam[i]+lam[j]+2*n-i-j+1))
    e = [0] * (N + 1)
    a = [1] + [0] * N
    for r in range(1, N + 1):
        e[r] = n-1 + int(r % 2 == 0) - n*int(r % M == 0)
        for s in args:
            e[r] -= int((r-s) % M == 0) + int((r+s) % M == 0)
        for _ in range(max(e[r], 0)):
            for w in range(r, N + 1):
                a[w] += a[w-r]
        for _ in range(max(-e[r], 0)):
            for w in range(N, r-1, -1):
                a[w] -= a[w-r]
    return a, e

results = []
for b in seeds:
    a = array_series(b)
    e = euler(a)
    rhs, predicted = product(b)
    coeff_bad = [(r, a[r], rhs[r]) for r in range(1, N+1) if a[r] != rhs[r]]
    exp_bad = [(r, e[r], predicted[r]) for r in range(1, N+1) if e[r] != predicted[r]]
    shift_bad = [(r, e[r], e[r+M]) for r in range(1, N-M+1) if e[r] != e[r+M]]
    print("boundary", b, "array counts at 22,44,66:", a[M::M])
    print("recovered first block:", e[1:M+1])
    for label, bad, checks in (("coefficients", coeff_bad, N),
                               ("product exponents", exp_bad, N),
                               ("period shifts", shift_bad, N-M)):
        print(label, "mismatches/checks:", (len(bad), checks), "first:", bad[:1])
    results.append((a, e))

for j, label in enumerate(("coefficient", "Euler exponent")):
    x, y = (res[j] for res in results)
    print("first between-boundary", label, "difference (degree,A,B):",
          next(((r, x[r], y[r]) for r in range(1, N+1) if x[r] != y[r]), None))
```
