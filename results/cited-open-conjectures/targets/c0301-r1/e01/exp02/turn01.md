```python
N = 256
k0, k1, k2 = 1, 3, 2
k = k0 + k1 + k2

# The only path centred at size -1 has boundary sum 1+3+2.
dp = {(k0, k2): [1] + [0] * N}
for even in range(2, N + 1, 2):
    odd = even - 1
    nxt = {}
    for total in range(min(k, N // even) + 1):
        for s in range(total + 1):
            w = total - s
            dest = [0] * (N + 1)
            for (u, v), src in dp.items():
                # Each outer endpoint can independently lie to the left or right.
                limit = min(k - max(u, s) - max(v, w),
                            (N - even * total) // odd)
                for h in range(limit + 1):
                    shift = even * total + odd * h
                    for i in range(N + 1 - shift):
                        dest[i + shift] += src[i]
            if any(dest):
                nxt[s, w] = dest
    dp = nxt

# Beyond size 256 all frequencies vanish. The path centred at 257
# imposes only s+w <= k, already enforced for every terminal state.
lhs = list(map(sum, zip(*dp.values())))

lam1, lam2 = k1 + k2, k2
period = 2 * k + 4
theta = (lam1 - lam2 + 1, lam1 + lam2 + 2)
log_derivative = [0] * (N + 1)
for d in range(1, N + 1):
    b = 1 + (d % 2 == 0) - 2 * (d % period == 0)
    for a in theta:
        b -= (d - a) % period == 0
        b -= (d + a) % period == 0
    for m in range(d, N + 1, d):
        log_derivative[m] += d * b

rhs = [1]
for j in range(1, N + 1):
    numerator = sum(rhs[j - m] * log_derivative[m] for m in range(1, j + 1))
    value, remainder = divmod(numerator, j)
    assert remainder == 0
    rhs.append(value)

diff = [(j, lhs[j], rhs[j]) for j in range(N + 1) if lhs[j] != rhs[j]]
print("period, theta exponents:", period, theta)
print("compared:", N + 1, "mismatches:", len(diff), "first:", diff[:1])
print("checkpoints (weight, LHS, RHS):")
for j in (0, 1, 2, 4, 16, 64, 128, 192, 255, 256):
    print(j, lhs[j], rhs[j])
```
