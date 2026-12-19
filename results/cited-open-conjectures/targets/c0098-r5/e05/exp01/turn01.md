```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict

p = 19
inv = [0] + [pow(x, -1, p) for x in range(1, p)]

def line_reps(m):
    def canonical(B):
        return min(tuple(sorted((x-a)*inv[(b-a) % p] % p for x in B))
                   for a in B for b in B if a != b)
    return sorted({canonical((0, 1) + rest)
                   for rest in combinations(range(2, p), m-2)})

# d counts nonhorizontal internal directions, represented by dx/dy.
def slope(a, b):
    x, y = a
    u, v = b
    return (x-u)*inv[(y-v) % p] % p if y != v else p

def slice_counts(B, cutoff):
    m = len(B)
    seed = [(x, 0) for x in B] + [(0, 1)]
    fixed = sum(1 << ((-x) % p) for x in B)
    unused = [i for i in range(p) if not (fixed >> i & 1)]
    points, req = [], []
    for y in range(1, p):
        for x in range(p):
            a = (x, y)
            if a == (0, 1):
                continue
            hits = Counter(slope(a, b) for b in seed)
            if max(hits.values()) >= m:
                continue
            need = sum(1 << h for h in hits if h != p)
            if (fixed | need).bit_count() <= cutoff:
                points.append(a)
                req.append(need)
    pair = [[slope(a, b) for b in points] for a in points]
    seed_hits = [tuple(slope(a, b) for b in seed) for a in points]
    counts = Counter()
    for d in range(m, cutoff+1):
        for extra in combinations(unused, d-m):
            mask = fixed | sum(1 << h for h in extra)
            allowed = mask | (1 << p)
            pool = [i for i, r in enumerate(req) if not (r & ~mask)]
            chosen = []
            def visit(pool, used):
                s = 1 + len(chosen)
                if used == mask:
                    counts[s, d] += 1
                if m+s+d+1 >= p:
                    return
                for pos, i in enumerate(pool):
                    hits = seed_hits[i] + tuple(pair[i][j] for j in chosen)
                    if len(hits) >= m and max(Counter(hits).values()) >= m:
                        continue
                    newused = used | req[i]
                    for j in chosen:
                        h = pair[i][j]
                        if h != p:
                            newused |= 1 << h
                    nxt = [j for j in pool[pos+1:] if allowed >> pair[i][j] & 1]
                    chosen.append(i)
                    visit(nxt, newused)
                    chosen.pop()
            visit(pool, fixed)
    return counts

# Enumerate possible populations and internal direction costs of the
# occupied planes through L. Costs > cutoff are deliberately relaxed.
def possible_patterns(m, counts, cutoff):
    out = set()
    for q in range(2, 18//m+1):
        opts = sorted((s,d) for d in range(m, 19-(q-1)*m)
                      for s in range(1, 19-m-d)
                      if d > cutoff or counts[s,d])
        def rec(start, left, mass, budget, prefix):
            if not left:
                if mass == 0:
                    out.add(tuple(prefix))
                return
            for i in range(start, len(opts)):
                s,d = opts[i]
                if left*s > mass:
                    break
                if d + (left-1)*m > budget:
                    continue
                # With only two occupied planes, chords from a fixed
                # off-L point to the other plane's s off-L points give s
                # distinct directions belonging to neither plane.
                if q == 2 and left == 1 and d + s > budget:
                    continue
                rec(i, left-1, mass-s, budget-d, prefix+[(s,d)])
        rec(0, q, p-m, p-1, [])
    return out

for m in (3, 4, 5):
    reps = line_reps(m)
    buckets = defaultdict(set)
    totals = Counter()
    per_line = Counter()
    for B in reps:
        c = slice_counts(B, 7)
        totals.update(c)
        pats = possible_patterns(m, c, 7)
        per_line[len(pats)] += 1
        for pat in pats:
            N = m + max(s for s,d in pat)
            buckets[N, len(pat)].add(pat)
    print("m =", m, "line representatives =", len(reps), flush=True)
    print("Exact normalized slice counts (d: {N: count}), d <= 7:",
          {d: {m+s: n for (s,j),n in sorted(totals.items()) if j==d}
           for d in range(m,8)}, flush=True)
    print("Remaining population/cost patterns by (N,q):",
          {key: len(v) for key,v in sorted(buckets.items())}, flush=True)
    print("Histogram: number of patterns per line representative:",
          dict(sorted(per_line.items())), flush=True)
    for key,v in sorted(buckets.items()):
        if len(v) <= 8:
            print(key, sorted(v), flush=True)
```
