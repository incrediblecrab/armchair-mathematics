```python
import itertools as it
import math
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

base = Path("/tmp/harborth9_0df60azi")
d = np.load(base / "profiles.npz")
H, S, order = d["H"], d["S"], d["order"]
target = 3 * math.comb(17, 9)

# Exact minimum over compatible profiles in one other direction.
# Nine forms are transverse to y; two others have the form y+3ax.
def conjugate_bound(h, cap):
    return tuple(sum(min(x, cap*k) for x in h) for k in range(1, len(h)+1))

shapes, related = {}, defaultdict(dict)
for hh, ss in zip(H, S):
    h, s = tuple(map(int, hh)), int(ss)
    t = tuple(sorted(h, reverse=True))
    shapes[t] = min(shapes.get(t, s), s)
    blocks = tuple(sorted((tuple(sorted(h[j::3], reverse=True)) for j in range(3)),
                          key=lambda v: (sum(v), v)))
    key = tuple(map(sum, blocks))
    related[key][blocks] = min(related[key].get(blocks, s), s)
shapes_by_score = sorted((s, tuple(it.accumulate(t))) for t, s in shapes.items())
trans_cache, rel_cache = {}, {}
def root_minima(h):
    t = tuple(sorted(h, reverse=True))
    if t not in trans_cache:
        b = conjugate_bound(t, 1)
        trans_cache[t] = next(s for s, q in shapes_by_score if all(x<=y for x,y in zip(q,b)))
    blocks = tuple(sorted((tuple(sorted(h[j::3], reverse=True)) for j in range(3)),
                          key=lambda v: (sum(v), v)))
    if blocks not in rel_cache:
        key = tuple(map(sum, blocks))
        bounds = [conjugate_bound(v, 3) for v in blocks]
        options = sorted((s, v) for v, s in related[key].items())
        for s, vv in options:
            if any(all(sum(row)==key[j] and
                       all(x<=y for x,y in zip(it.accumulate(row),bounds[j]))
                       for j,row in enumerate(p)) for p in set(it.permutations(vv))):
                rel_cache[blocks] = s
                break
    return trans_cache[t], rel_cache[blocks]

# Also lower-bound the *joint* score sum using a positive contribution to N.
# For an occupancy k, Kneser gives the entire horizontal sumset if the
# sum of the cardinality increments is >=8 mod 9 and >=2 mod 3.
inc = {}
for c in range(10):
    rows = list(it.combinations(range(9), c))
    for k in range(c+1):
        m9, m3 = 9, 3
        for row in rows:
            z = {sum(u)%9 for u in it.combinations(row, k)}
            m9, m3 = min(m9,len(z)), min(m3,len({v%3 for v in z}))
        inc[c,k] = (m9-1,m3-1)

def universal_occupancy(h):
    # DP for all occupancies: height, size, saturated increment mod 3;
    # value = maximum attainable increment mod 9 with those constraints.
    states = {(0,0,0):0}
    for j,c in enumerate(h):
        if not c:
            continue
        nd = {}
        for (z,l,b), a in states.items():
            for k in range(min(c,9-l)+1):
                u,v = inc[c,k]
                key = ((z+j*k)%9,l+k,min(2,b+v))
                nd[key] = max(nd.get(key,-1), a+u)
        states = nd
    return states.get((0,9,2),-1) >= 8

out = Counter()
remain = []
root_bounds = []
for i in order:
    h = tuple(map(int,H[i]))
    s = int(S[i])
    a,b = root_minima(h)
    root_bounds.append((a,b))
    # No assumption here that this profile minimizes score for the point set.
    if s+9*a+2*b > target:
        reason = "independent score minima"
    elif 9 in h:
        reason = "full row"
    elif universal_occupancy(h):
        reason = "joint occupancy score bound"
    else:
        reason = "branch"
        remain.append(i)
    out[reason,h[0]] += 1
np.savez(base/"roots.npz", remain=remain, minima=root_bounds)
print("classification by reason and largest bin:", sorted(out.items()))
print("classes remaining:",len(remain))
print("first remaining (h,score,realizations):")
for i in remain[:40]:
    print("".join(map(str,H[i])),int(S[i]),int(d["R"][i]))
```

