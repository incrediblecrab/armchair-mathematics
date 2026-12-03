```python
from collections import Counter

# Independent short-orbit check. A non-diameter edge has a unique form
# {i,i+d}, 1 <= d <= 7. Half-turn invariance makes its start i a residue mod 8.
def rot(m, j):
    return ((m << j) | (m >> (8-j))) & 255

def edge(u, v):
    return tuple(sorted((u % 16, v % 16)))

for t in (0, 4):
    options = []
    for d in range(1, 8):
        choices = []
        for m in range(256):
            starts = tuple(i for i in range(8) if m >> i & 1)
            if sum(1 << ((t-d-i) % 8) for i in starts) != m:
                continue
            c = [(m & rot(m, j)).bit_count() for j in (1, 2, 3, 4)]
            if max(c[:3]) > 1 or c[3] != 0:
                continue
            lags = c[0] | (c[1] << 1) | (c[2] << 2)
            choices.append((starts, lags))
        options.append(choices)

    profiles, excess = Counter(), Counter()

    def search(d, size, used, masks):
        if d == 8:
            if size != 7 or used != 7:
                return
            F = {(0, 8), (4, 12)}
            for step, starts in enumerate(masks, 1):
                for i in starts:
                    for h in (0, 8):
                        F.add(edge(i+h, i+h+step))
            assert len(F) == 16
            assert {edge(t-u, t-v) for u, v in F} == F
            assert {edge(u+8, v+8) for u, v in F} == F
            assert all(len(F & {edge(u+j, v+j) for u, v in F}) == 2
                       for j in range(1, 8))
            deg = Counter(v for e in F for v in e)
            profiles[tuple(sorted(map(len, masks), reverse=True))] += 1
            excess[sum(max(0, deg[v]-2) for v in range(8))] += 1
            return
        for starts, lags in options[d-1]:
            if size + len(starts) <= 7 and not (used & lags):
                search(d+1, size+len(starts), used | lags, masks + [starts])

    search(1, 0, 0, [])
    print("reflection parameter:", t, "step-size profiles:", dict(profiles))
    print("degree-excess histogram:", sorted(excess.items()),
          "exact 2-factors:", excess[0])
```
