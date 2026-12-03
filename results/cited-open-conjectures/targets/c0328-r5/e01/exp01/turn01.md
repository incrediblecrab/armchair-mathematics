```python
from math import comb

G = [[1] for _ in range(8)]  # Initially G(r,0) = 1.
stats = {b: [0, 0, 0, 0, 0] for b in range(3, 8)}
min_rise = {}
first_failure = None

for c in range(1, 1001):
    for b in range(1, 8):
        p = [0] * b + G[b]  # q^b G(b,c-1)
        for k, v in enumerate(G[b - 1]):  # G(b-1,c)
            p[k] += v
        G[b] = p

        if (b, c) == (3, 4):
            control_left = p
        if (b, c) == (2, 6):
            control_right = p
        if b < 3 or c < b or (b * c) % 2:
            continue

        assert p == p[::-1] and sum(p) == comb(b + c, b)
        d = b * c // 2
        rises = [p[k] - p[k - 1] for k in range(2, d + 1, 2)]
        m = min(rises)
        min_rise[b] = min(m, min_rise.get(b, m))
        s = stats[b]
        s[0] += 1
        s[1] += len(rises)
        s[2] += rises.count(1)
        s[3] += rises.count(0)
        s[4] += sum(x < 0 for x in rises)

        if m < 1 and first_failure is None:
            k = next(k for k in range(2, d + 1, 2) if p[k] <= p[k - 1])
            # Through degree d, [q^j]G(2,d) = floor(j/2) + 1.
            first_failure = (2, b, c, d, k,
                             p[k - 1] - ((k - 1) // 2 + 1),
                             p[k] - (k // 2 + 1))

print("b rectangles even_ranks rise=1 rise=0 rise<0 min_rise")
for b, s in stats.items():
    print(b, *s, min_rise[b])
print("total", *map(sum, zip(*stats.values())), min(min_rise.values()))
print("first failure (a,b,c,d,k,D[k-1],D[k]):", first_failure)
print("control D[0..12]:", [x - y for x, y in zip(control_left, control_right)])
```
