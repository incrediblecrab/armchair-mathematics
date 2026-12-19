```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from math import comb, prod
import json, tempfile
from pathlib import Path

T = comb(17, 8)
def profiles(left, slots):
    if slots == 1:
        if 0 <= left <= 8:
            yield (left,)
        return
    for v in range(max(0, left-8*(slots-1)), min(8, left)+1):
        for tail in profiles(left-v, slots-1):
            yield (v,) + tail

perms = [tuple((u*i+t) % 8 for i in range(8))
         for u in (1, 3, 5, 7) for t in range(8)]

def score(c):
    # Eight 16-bit lanes: even the largest coefficient is at most T < 65536.
    D = [1] + [0]*8
    mask = (1 << 128)-1
    for y, m in enumerate(c):
        s = 16*y
        for _ in range(m):
            for j in range(8, 0, -1):
                a = D[j-1]
                D[j] += ((a << s) & mask) | (a >> (128-s))
    H = [(D[8] >> (16*i)) & 65535 for i in range(8)]
    assert sum(H) == T
    return 48*H[0] - 12*(H[0]+H[4]) - 3*sum(H[::2]) - T

# An occupancy already excludes every lift if its horizontal sumset must be
# all of C8. Use Kneser in the quotient by its actual stabilizer, whose
# index for a proper sumset would have to be 2, 4, or 8.
ds = (2, 4, 8)
bounds = {}
for m in range(9):
    samples = list(combinations(range(8), m))
    for k in range(m+1):
        best = [d-1 for d in ds]
        for X in samples:
            sums = {sum(S) % 8 for S in combinations(X, k)}
            for i, d in enumerate(ds):
                best[i] = min(best[i], len({s % d for s in sums})-1)
        bounds[m,k] = tuple(best)

@lru_cache(None)
def smallside(c):
    bins = {}
    for ks in product(*(range(v+1) for v in c)):
        j = sum(ks)
        if j <= 8:
            h = sum(i*k for i,k in enumerate(ks)) % 8
            bins.setdefault((j,h), []).append(ks)
    return bins

def occupancies(c):
    L, R = smallside(c[:4]), smallside(c[4:])
    for (j,h), ls in L.items():
        rs = R.get((8-j, (-h-4*(8-j)) % 8), ())
        for a in ls:
            for b in rs:
                yield a+b

def forced(c):
    for k in occupancies(c):
        v = [bounds[a,b] for a,b in zip(c,k) if 0 < b < a]
        if all(sum(w[i] for w in v) >= d-1 for i,d in enumerate(ds)):
            return True
    return False

seen = set()
all_count = Counter()
nonpos = Counter()
left = []
minimum = None
for c in profiles(17, 8):
    if c in seen:
        continue
    orbit = {tuple(c[i] for i in p) for p in perms}
    seen.update(orbit)
    s = score(c)
    all_count['orbits'] += 1
    all_count['labeled'] += len(orbit)
    if minimum is None or s < minimum[0]:
        minimum = (s,c)
    if s <= 0:
        nonpos['negative' if s < 0 else 'zero'] += 1
        nonpos['labeled'] += len(orbit)
        if not forced(c):
            left.append((c,s))
assert len(seen) == comb(24,7)-8*comb(15,7)
ways = Counter(sum(a) for a in product(range(3), repeat=4))
print("all:", dict(all_count), "retained by score:", dict(nonpos), "minimum:", minimum)
print("after Kneser occupancy sieve:", len(left),
      "by largest row:", sorted(Counter(max(c) for c,s in left).items()))
print("labeled residue refinements before further pruning:",
      sum(prod(ways[m] for m in c) for c,s in left))
print("first residual profiles:", left[:12])
out = Path(tempfile.mkdtemp(prefix="harborth8_")) / "profiles.json"
out.write_text(json.dumps(left))
print("residual profile file:", out)
```
