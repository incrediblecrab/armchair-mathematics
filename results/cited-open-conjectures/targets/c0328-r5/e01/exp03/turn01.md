```python
from itertools import accumulate

K = 2002
h = [1] + [0] * K
pairs = ranks = negative = zero = 0
minima = []
first_drop = None

for b in range(2, 25):
    for k in range(b, K + 1):
        h[k] += h[k - b]
    if b == 3:
        h3 = h.copy()
    if b < 5:
        continue

    prefix = list(accumulate(h, initial=0))
    best = None
    for c in range(b, 1001):
        if b * c % 3:
            continue
        d = b * c // 3
        end = min(d, 2 * c + 2)
        pairs += 1
        ranks += end - c
        for k in range(c + 1, end + 1):
            t = k - c
            correction = prefix[t] - prefix[max(0, t - b)]
            slope = h[k] - correction - h3[k]
            if best is None or slope < best[0]:
                best = (slope, (3, b, c, d, k), (h[k], correction, h3[k]))
            if slope < 0:
                negative += 1
                if first_drop is None:
                    first_drop = (slope, (3, b, c, d, k), (h[k], correction, h3[k]))
            elif slope == 0:
                zero += 1
    minima.append(best)

print("pairs, ranks, negative, zero, positive:", pairs, ranks, negative, zero, ranks-negative-zero)
print("minimum slope by b:", [(row[1][1], row[0]) for row in minima])
print("global minimum (slope, (a,b,c,d,k), three terms):", min(minima))
print("first negative:", first_drop)

def gaussian(r, s, k):
    p = [1] + [0] * k
    for i in range(1, r + 1):
        for j in range(i, k + 1):
            p[j] += p[j - i]
        for j in range(k, s + i - 1, -1):
            p[j] -= p[j - s - i]
    return p

for slope, (a, b, c, d, k), terms in dict.fromkeys(
    row for row in (min(minima), first_drop) if row is not None
):
    g, f = gaussian(b, c, k), gaussian(a, d, k)
    prev, curr = g[k-1] - f[k-1], g[k] - f[k]
    assert curr - prev == slope == terms[0] - terms[1] - terms[2]
    print("direct product check (a,b,c,d,k), D[k-1], D[k]:", (a,b,c,d,k), prev, curr)
```
