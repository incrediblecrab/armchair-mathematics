```python
from itertools import combinations
from collections import Counter
import json
from pathlib import Path
from time import monotonic

p = 23
inv = [0] + [pow(i, -1, p) for i in range(1, p)]
bits = [1 << i for i in range(p)]
def mask(xs):
    return sum(bits[x] for x in xs)

def affine_reps(n):
    # Every orbit has a member containing 0 and 1. Its normalized members
    # are exactly the images that send an ordered pair of its elements to 0,1.
    seen, reps = set(), []
    for tail in combinations(range(2, p), n-2):
        A = (0, 1) + tail
        if mask(A) in seen:
            continue
        reps.append(A)
        for a in A:
            for b in A:
                if a != b:
                    u = inv[(b-a) % p]
                    seen.add(mask(tuple((u*(x-a)) % p for x in A)))
    return reps

def improve(A, P, B, best):
    n, k = len(P), len(A)
    if n <= best:
        return best
    adj = [0]*n
    lines = {}
    for i, (x, y) in enumerate(P):
        for j in range(i):
            xx, yy = P[j]
            h = (x-xx)*inv[(y-yy) % p] % p if y != yy else p
            if h != p and not (bits[h] & B):
                continue
            adj[i] |= 1 << j
            adj[j] |= 1 << i
            key = (h, (x-h*y) % p if h != p else y)
            lines[key] = lines.get(key, 0) | (1 << i) | (1 << j)
    incident = [[] for _ in P]
    for (h, t), lm in lines.items():
        limit = k - int(h != p and t in A)
        if lm.bit_count() > limit:
            for i in range(n):
                if lm >> i & 1:
                    incident[i].append((lm, limit))
    def visit(pool, chosen, size):
        nonlocal best
        if size > best:
            best = size
        while size + pool.bit_count() > best:
            v = pool & -pool
            pool ^= v
            i = v.bit_length()-1
            rest, take = pool & adj[i], chosen | v
            for lm, limit in incident[i]:
                if (take & lm).bit_count() >= limit:
                    rest &= ~lm
            visit(rest, take, size+1)
    visit((1 << n)-1, 0, 0)
    return best

start = monotonic()
reps = {d: affine_reps(d) for d in range(3, 9)}
axes = sum((reps[k] for k in (3, 4, 5)), [])
caps = {A: {} for A in axes}
for d in range(3, 9):
    eligible = [(A, mask(A)) for A in axes if len(A) <= d]
    for A, _ in eligible:
        caps[A][d] = caps[A].get(d-1, 0)
    for S in reps[d]:
        B = mask(S)
        # Slopes at axial points 0,1 uniquely specify an off-axis point.
        catalog = []
        for b in S:
            for c in S:
                if b == c:
                    continue
                y = inv[(b-c) % p]
                x = b*y % p
                catalog.append((mask(tuple((x-y*s) % p for s in S)), (x,y)))
        for A, am in eligible:
            P = [q for good, q in catalog if good & am == am]
            caps[A][d] = improve(A, P, B, caps[A][d])
    print("d", d, "B orbits", len(reps[d]), "capacity:axis count",
          {k:dict(sorted(Counter(caps[A][d] for A in reps[k]).items()))
           for k in (3,4,5) if k <= d}, flush=True)

rows = [[list(A), [caps[A][d] for d in range(len(A),9)]] for A in axes]
Path("p23_axcap_8.json").write_text(json.dumps(rows))
print("whole-profile counts (budgets k through 8)")
for k in (3,4,5):
    print(k, sorted(Counter(tuple(v) for a,v in rows if len(a)==k).items()))
print("seconds", round(monotonic()-start,2))
```
