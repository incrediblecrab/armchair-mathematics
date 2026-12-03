```python
N, K, P = 192, 6, 16
states = [(a, b) for a in range(K + 1) for b in range(K + 1 - a)]
one = [1] + [0] * N

# At even size 192 the unique tail of weight <= 192 is all zeros.
F = {state: one for state in states}
for odd in range(N - 1, 0, -2):
    G = {}
    for a, b in states:
        row = [0] * (N + 1)
        for (c, d), tail in F.items():
            base = (odd + 1) * (c + d)
            cap = K - max(a, c) - max(b, d)
            for u in range(1 + min(cap, (N - base) // odd)):
                shift = base + odd * u
                for j in range(N + 1 - shift):
                    row[j + shift] += tail[j]
        G[a, b] = row
    F = G

def euler_exponents(f):
    assert f[0] == 1
    R = f.copy()
    E = [0] * (N + 1)
    for r in range(1, N + 1):
        e = E[r] = R[r]
        if e == 0:
            continue
        old = R.copy()
        factor = 1
        for j in range(1, N // r + 1):
            # [x^j](1-x)^e, valid also for negative e.
            factor = factor * (j - 1 - e) // j
            if factor == 0:
                break
            shift = j * r
            for i in range(N + 1 - shift):
                R[i + shift] += factor * old[i]
    assert R == one
    return E

period_fails, product_fails, profiles = [], [], set()
for (a, b), f in F.items():
    triple = (a, K - a - b, b)
    E = euler_exponents(f)
    profiles.add(tuple(E[1:P + 1]))
    for r in range(1, N - P + 1):
        if E[r] != E[r + P]:
            period_fails.append((r, triple, E[r], E[r + P]))

    s, t = triple[1] + 1, triple[1] + 2 * b + 2
    residues = [v % P for v in (s, -s, t, -t)]
    for r in range(1, N + 1):
        predicted = 1 + (r % 2 == 0) - 2 * (r % P == 0) - residues.count(r % P)
        if E[r] != predicted:
            product_fails.append((r, triple, E[r], predicted))

    if triple == (2, 2, 2):
        print("Example", triple, "F[0:17] =", f[:17], "F[192] =", f[N])
        print("Example e[1..16] =", E[1:17], "e[177..192] =", E[177:193])

print("Boundaries:", len(F), "distinct first-period profiles:", len(profiles))
print("Period mismatches:", len(period_fails), "of", len(F) * (N - P))
print("Explicit-product exponent mismatches:", len(product_fails), "of", len(F) * N)
if period_fails:
    r, (a, h, b), x, y = min(period_fails)
    print("Period witness: triple, r, e_r, e_(r+16) =", (a, h, b), r, x, y)
    print("Coefficients from degree 0 through", r + P, "=", F[a, b][:r + P + 1])
if product_fails:
    r, (a, h, b), x, y = min(product_fails)
    f = F[a, b]
    print("First product mismatch: triple, degree =", (a, h, b), r)
    print("Array coefficient prefix =", f[:r + 1])
    # Lower exponents agree, so the coefficient difference at r is exactly x-y.
    print("Array coefficient, proposed coefficient =", f[r], f[r] - (x - y))
```
