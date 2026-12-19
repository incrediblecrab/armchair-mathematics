```python
from itertools import chain

exceptions = {(5, 6), (5, 10), (5, 14), (6, 6), (6, 7),
              (6, 9), (6, 11), (6, 13), (7, 10)}

def h(n):
    if n < 0:
        return 0
    # y has the parity of n and lies between 0 and n//3.
    return (n // 3 + 2 - n % 2) // 2

def denominator(b, limit):
    p = [1] + [0] * limit
    for i in range(2, b + 1):
        for k in range(i, limit + 1):
            p[k] += p[k - i]
    return p

def first_differences(b, c, p):
    limit = b * c // 2
    v = p[:limit + 1]
    for shift in range(c + 1, c + b + 1):
        for k in range(limit, shift - 1, -1):
            v[k] -= v[k - shift]
    return v

rectangles = skipped = 0
counts = {group: [0, 0, 0] for group in ("k=d", "all eligible")}
best = {}
best_by_b = {}
for b in range(5, 21):
    p = denominator(b, b * 180 // 2)
    for c in range(b, 181):
        if b * c % 3:
            continue
        if (b, c) in exceptions:
            skipped += 1
            continue
        rectangles += 1
        d, mid = b * c // 3, b * c // 2
        wide = first_differences(b, c, p)
        assert min(wide[2:]) >= 1, (b, c)
        for k in chain((d,), range(c + 1, d), range(d + 1, mid + 1)):
            thin = h(k) - h(k - d - 1) - h(k - d - 2) - h(k - d - 3)
            if thin < 2 and k != d:
                continue
            gap = wide[k] - thin
            record = (gap, b, c, d, k, wide[k], thin)
            for group in (("k=d", "all eligible") if k == d else ("all eligible",)):
                counts[group][0] += 1
                counts[group][1] += gap < 0
                counts[group][2] += gap == 0
                if group not in best or record < best[group]:
                    best[group] = record
            if b not in best_by_b or gap < best_by_b[b]:
                best_by_b[b] = gap

print("rectangles searched:", rectangles, "divisible exceptions skipped:", skipped)
print("minimum gap by b:", best_by_b)
for group, (tested, failures, ties) in counts.items():
    gap, b, c, d, k, w, t = best[group]
    print(group, "tested:", tested, "failures:", failures, "ties:", ties)
    print("minimum (gap,b,c,d,k,Hwide,Hthin):", best[group])
    # Rebuild both adjacent coefficient pairs directly from the Gaussian product,
    # this time retaining the denominator factor (1-q).
    pairs = []
    for r, s in ((b, c), (3, d)):
        v = [1] + [0] * k
        for i in range(1, r + 1):
            for j in range(i, k + 1):
                v[j] += v[j - i]
            for j in range(k, s + i - 1, -1):
                v[j] -= v[j - s - i]
        pairs.append((v[k - 1], v[k]))
    assert [y - x for x, y in pairs] == [w, t]
    print("coefficients at k-1,k (wide then thin):", pairs)
```
