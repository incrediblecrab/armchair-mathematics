```python
pairs = ranks = negative = ties = 0
best = None
by_b = {}

for c in range(5, 402, 2):
    B = min(25, c)
    K = B * c // 3
    f = [1] + [0] * K
    for b in range(1, B + 1):
        # In (1-q)G(b,c), the denominator factor for b=1 cancels.
        if b > 1:
            for j in range(b, K + 1):
                f[j] += f[j - b]
        shift = c + b
        for j in range(K, shift - 1, -1):
            f[j] -= f[j - shift]

        if b < 5 or b % 2 == 0 or b * c % 3:
            continue
        pairs += 1
        d = b * c // 3
        for k in range(6 * (c // 6 + 1), d + 1, 6):
            narrow = k // 6 + 1
            margin = f[k] - narrow
            row = (margin, b, c, d, k, f[k], narrow)
            ranks += 1
            negative += (margin < 0)
            if b not in by_b or margin < by_b[b]:
                by_b[b] = margin
            if best is None or margin < best[0]:
                best, ties = row, 1
            elif margin == best[0]:
                best, ties = min(best, row), ties + 1

print("eligible pairs, tested ranks, negative margins:", pairs, ranks, negative)
print("minimum (margin,b,c,d,k,wide gain,narrow gain):", best)
print("number attaining minimum:", ties)
print("least margin by b:", sorted(by_b.items()))

def adjacent_coefficients(r, s, k):
    p = [1] + [0] * k
    for i in range(1, r + 1):
        for j in range(i, k + 1):
            p[j] += p[j - i]
        for j in range(k, s + i - 1, -1):
            p[j] -= p[j - s - i]
    return p[k - 1], p[k]

margin, b, c, d, k, wide, narrow = best
W = adjacent_coefficients(b, c, k)
N = adjacent_coefficients(3, d, k)
assert (W[1] - W[0], N[1] - N[0]) == (wide, narrow)
print("coefficients at ranks k-1,k for G(b,c) and G(3,d):", W, N)
```
