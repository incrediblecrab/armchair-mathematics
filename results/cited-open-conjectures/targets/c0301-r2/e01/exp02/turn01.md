```python
N = 180
cases = [(1, 5, 1), (2, 3, 2), (3, 1, 3)]

def admissible_counts(k0, k1, k2):
    k = k0 + k1 + k2
    # The unique path centered at -1 has sum k; boundary labels have no weight.
    dp = {(k0, k2): [1] + [0] * N}
    for odd in range(1, N + 2, 2):  # Includes 181, forcing a zero-padding step.
        even = odd + 1
        limit = min(k, N // even)
        nxt = {}
        for A in range(limit + 1):
            for B in range(limit - A + 1):
                base = even * (A + B)
                dst = [0] * (N + 1)
                for (a, b), src in dp.items():
                    # Each outer row independently chooses its left or right vertex.
                    cap = min(k - max(a, A) - max(b, B), (N - base) // odd)
                    for u in range(cap + 1):
                        shift = base + odd * u
                        for j in range(shift, N + 1):
                            dst[j] += src[j - shift]
                if any(dst):
                    nxt[A, B] = dst
        dp = nxt
    assert set(dp) == {(0, 0)}
    return dp[0, 0]

def product_counts(k0, k1, k2):
    M = 2 * (k0 + k1 + k2) + 4
    l1, l2 = k1 + k2, k2
    r, t = l1 - l2 + 1, l1 + l2 + 2
    coeff = [1] + [0] * N
    for step in (1, 2):
        for d in range(step, N + 1, step):
            for j in range(d, N + 1):
                coeff[j] += coeff[j - d]
    # Keep both progressions even when t == M-t.
    for start in (M, M, r, M - r, t, M - t):
        for d in range(start, N + 1, M):
            for j in range(N, d - 1, -1):
                coeff[j] -= coeff[j - d]
    return coeff

for case in cases:
    lhs, rhs = admissible_counts(*case), product_counts(*case)
    bad = [j for j in range(N + 1) if lhs[j] != rhs[j]]
    print("case:", case, "degrees compared:", N + 1, "mismatches:", len(bad))
    print("first unequal (degree, LHS, RHS):",
          (bad[0], lhs[bad[0]], rhs[bad[0]]) if bad else None)
    print("checkpoints (degree, LHS, RHS):", [(j, lhs[j], rhs[j]) for j in (9, 171, 180)])
```
