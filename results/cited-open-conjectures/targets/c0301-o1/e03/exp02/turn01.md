```python
K, M, N = 7, 18, 135
targets = [(1, 5, 1), (2, 3, 2), (3, 1, 3)]
states = [(a, b) for a in range(K + 1) for b in range(K - a + 1)]
one = [1] + [0] * N

def add_shift(dst, src, shift, scale=1):
    for d in range(shift, N + 1):
        dst[d] += scale * src[d - shift]

# D[a,b] denotes the boundary (a, K-a-b, b).
# At z=q^136 only the empty partition contributes modulo q^136.
D = {s: one for s in states}
for h in range(134, -1, -2):
    cur = {}
    for middle in range(K + 1):
        for a in range(K - middle + 1):
            b = K - middle - a
            row = cur[a + 1, b].copy() if middle else [0] * (N + 1)
            for i in range(a + 1):
                for j in range(K - a + 1):
                    if middle == 0:  # (4.9) at z=q^h
                        shift = (h + 2) * (i + j)
                    else:            # (4.8) at z=q^h
                        shift = (h + 1) * (K + i - a + min(0, j - b)) + i + j
                    add_shift(row, D[i, j], shift)
            cur[a, b] = row
    D = cur

# Independent path count. The terminal even column, at size 136, must be zero.
tail = {s: one if s == (0, 0) else [0] * (N + 1) for s in states}
for odd in range(135, 0, -2):
    cur = {}
    for a, b in states:
        row = [0] * (N + 1)
        for i, j in states:
            base = (odd + 1) * (i + j)
            cap = min(K - max(a, i) - max(b, j), (N - base) // odd)
            for x in range(cap + 1):
                add_shift(row, tail[i, j], base + odd * x)
        cur[a, b] = row
    tail = cur

def times_factor(p, r, power):
    """Multiply by (1-q^r)^power modulo q^(N+1), for any integer power."""
    out, coeff = p.copy(), 1
    for t in range(1, N // r + 1):
        coeff, rem = divmod(coeff * (t - 1 - power), t)
        assert rem == 0
        if coeff == 0:
            break
        add_shift(out, p, t * r, coeff)
    return out

midpoints = list(range(9, N + 1, M))
print("midpoint degrees:", midpoints)
for a, c, b in targets:
    f = D[a, b]
    diff = next(((d, f[d], tail[a, b][d]) for d in range(N + 1)
                 if f[d] != tail[a, b][d]), None)
    assert diff is None, ("recurrence vs path count", (a, c, b), diff)

    residual, e = f.copy(), [0]
    for r in range(1, N + 1):
        e.append(residual[r])
        residual = times_factor(residual, r, e[r])
    assert residual == one

    u, v = c + 1, c + 2 * b + 2
    theta_residues = [u, M - u, v, M - v]  # retain coincident progressions
    predicted = one.copy()
    for r in range(1, N + 1):
        er = 1 + (r % 2 == 0) - 2 * (r % M == 0) - theta_residues.count(r % M)
        predicted = times_factor(predicted, r, -er)

    bad_coeff = [(d, f[d], predicted[d]) for d in range(N + 1) if f[d] != predicted[d]]
    bad_period = [(r, r + M, e[r], e[r + M]) for r in range(1, N - M + 1)
                  if e[r] != e[r + M]]
    print("boundary:", (a, c, b), "| recurrences and paths agree through", N)
    print("midpoint counts:", [f[r] for r in midpoints])
    print("midpoint exponents:", [e[r] for r in midpoints])
    print("first exponent block:", e[1:M + 1])
    print("product coefficient mismatches (count, first):", len(bad_coeff), bad_coeff[:1])
    print("period mismatches out of 117 (count, first):", len(bad_period), bad_period[:1])
```
