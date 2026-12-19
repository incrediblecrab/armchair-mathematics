```python
from collections import Counter
from heapq import heappop, heappush
from math import isqrt, lcm
from random import Random

rng = Random(643)
S = 10**12 * lcm(*range(1, 13))
# qlo/S <= (1/sqrt(a) - 1/sqrt(b))**2 <= qhi/S, using integers only.
bounds = {}
for a in range(2, 13):
    for b in range(a, 13):
        t = isqrt(4*S*S // (a*b))
        hi = S//a + S//b - t
        bounds[a, b] = hi - int(t*t*a*b != 4*S*S), hi

def choices(d, b):
    out = {}
    for h in range(0, b+1, 2):
        # Flipping Gray bit j complements the low j+1 bits of the rim index.
        js = [h ^ ((1 << (j+1))-1) for j in range(d)]
        js = [v for v in js if v <= b and abs(v-h) > 1]
        if js:
            out[h] = js
    return out

def measure(b, H, opts):
    chords = [(h, v) for h in H for v in opts[h]]
    deg = Counter(u for e in chords for u in e)
    terminals = sorted(set(deg) | {0, b})
    adj = {u: [] for u in terminals}
    for u, v in zip(terminals, terminals[1:]):
        adj[u].append((v, v-u))
        adj[v].append((u, v-u))
    for u, v in chords:
        adj[u].append((v, 1))
        adj[v].append((u, 1))
    dist, heap = {0: 0}, [(0, 0)]
    while heap:
        s, u = heappop(heap)
        if dist[u] != s:
            continue
        if u == b:
            break
        for v, w in adj[u]:
            if s+w < dist.get(v, b+1):
                dist[v] = s+w
                heappush(heap, (s+w, v))
    rim = {i for u in deg for i in (u-1, u)}
    hist = Counter()
    for u, v in chords + [(i, i+1) for i in rim]:
        a, c = sorted((2+deg[u], 2+deg[v]))
        if a != c:
            hist[a, c] += 1
    lo = sum(k*bounds[p][0] for p, k in hist.items())
    hi = sum(k*bounds[p][1] for p, k in hist.items())
    return s, hist, lo, hi

def search(d, arcs, exhaustive):
    n = 1 << d
    best, counts = {}, Counter()
    for b in arcs:
        assert 3*b <= n
        opts = choices(d, b)
        hs = tuple(opts)
        if exhaustive:
            subsets = (tuple(h for i, h in enumerate(hs) if mask >> i & 1)
                       for mask in range(1, 1 << len(hs)))
        else:
            samples = {hs}
            for step in (2, 3, 4, 8, 16):
                samples.update(hs[r::step] for r in range(step))
            for p in (1/64, 1/16, 1/4, 1/2, 3/4):
                for _ in range(8):
                    samples.add(tuple(h for h in hs if rng.random() < p))
            subsets = sorted(samples - {()})
        for H in subsets:
            s, hist, lo, hi = measure(b, H, opts)
            saving = b-s
            assert saving >= 2 and saving % 2 == 0
            counts["tested"] += 1
            counts["multi"] += len(H) >= 3
            if hi >= S*saving:
                print("RECHECK", d, b, H, s, sorted(hist.items()), lo, hi, S)
                return
            for key in (("all", "multi") if len(H) >= 3 else ("all",)):
                if key not in best or hi*best[key][1] > best[key][0]*saving:
                    best[key] = (hi, saving, b, H, s, hist, lo)
    print("d =", d, "exhaustive =", exhaustive, "counts =", dict(counts))
    for key, (hi, saving, b, H, s, hist, lo) in best.items():
        # This upper bound on the maximum ratio covers every tested graph in the group.
        ppm = (10**6*hi + S*saving-1)//(S*saving)
        print(key, "Q/(b-s) <=", ppm, "/ 1000000;",
              "extremal upper-bound witness: b =", b, "s =", s, "|H| =", len(H),
              "H =", H if len(H) <= 64 else "(omitted)",
              "unequal degree pairs =", sorted(hist.items()))

search(7, range(3, 32), True)
for d in (8, 10, 12):
    n = 1 << d
    search(d, (n//8-1, n//4-1, n//3), False)
```
