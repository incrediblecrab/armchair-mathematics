```python
def array_coefficients(a, N):
    k = 2*a + 1
    # The path through label -1 has fixed weight a + 1 + a = k.
    states = {(a, a): [1] + [0]*N}
    for even in range(2, N + 1, 2):
        odd = even - 1
        next_states = {}
        for total in range(min(k, N // even) + 1):
            for U in range(total + 1):
                V = total - U
                dst = [0]*(N + 1)
                for (u, v), src in states.items():
                    cap = min(k - max(u, U) - max(v, V),
                              (N - even*total) // odd)
                    for w in range(cap + 1):
                        shift = even*total + odd*w
                        for j in range(N - shift + 1):
                            dst[j + shift] += src[j]
                if any(dst):
                    next_states[U, V] = dst
        states = next_states
    # Above N all entries are zero; the remaining path bound is U + V <= k.
    return list(map(sum, zip(*states.values())))

def product_coefficients(a, N):
    k0, k1, k2 = a, 1, a
    M = 2*(k0 + k1 + k2) + 4
    l1, l2 = k1 + k2, k2
    x, y = l1 - l2 + 1, l1 + l2 + 2
    p = [1] + [0]*N
    for step in (1, 2):
        for d in range(step, N + 1, step):
            for j in range(d, N + 1):
                p[j] += p[j - d]
    # Keep both occurrences even when y = M-y.
    for start in (M, M, x, M-x, y, M-y):
        for d in range(start, N + 1, M):
            for j in range(N, d - 1, -1):
                p[j] -= p[j - d]
    return p

for a in (1, 2, 3):
    M = 4*a + 6
    N = 12*M
    lhs = array_coefficients(a, N)
    rhs = product_coefficients(a, N)
    diffs = [j for j in range(N + 1) if lhs[j] != rhs[j]]
    print("boundary", (a, 1, a), "M", M, "compared", N + 1,
          "mismatches", len(diffs),
          "first (degree,LHS,RHS)",
          (diffs[0], lhs[diffs[0]], rhs[diffs[0]]) if diffs else None)
    print("checkpoints (degree,LHS,RHS):",
          [(j, lhs[j], rhs[j]) for j in (M//2, N - M//2, N)])
```
