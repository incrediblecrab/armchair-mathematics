```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json, tempfile

# Include diagonal pairs: (a+iq)^2 is a square too. Sort by pair sum.
P = sorted((i+j, i*j, i, j) for j in range(57) for i in range(j+1))
lines = {}
for k, (s, t, i, j) in enumerate(P):
    slopes = defaultdict(list)
    for h in range(k+1, len(P)):
        z, w, l, r = P[h]
        if z == s or i in (l, r) or j in (l, r):
            continue
        v, u = z-s, w-t
        g = gcd(u, v)
        slopes[u//g, v//g].append(h)
    for (u, v), hs in slopes.items():
        key = (u, v, v*t-u*s)  # v*ij = u*(i+j) + c
        if len(hs) >= 3 and key not in lines:
            lines[key] = [P[n] for n in [k]+hs]

# Lines omitted above have a common index in every pair. Their sums are
# just translates of the other indices, so a four-AP gives no new mask.
def exceptional_possible(indices, u, v):
    w = [v*i-u for i in indices if v*i != u]
    if not w:
        return True
    return all(w[0]*t >= 0 and isqrt(w[0]*t)**2 == w[0]*t for t in w)

def has_ap(m):
    return any(m & (m >> d) & (m >> (2*d)) & (m >> (3*d))
               for d in range(1, 19))

cert, tally = {}, Counter()
for (u, v, c), pts in lines.items():
    pairs = {s:(i,j) for s,t,i,j in pts}
    assert len(pairs) == len(pts)
    for s, z in combinations(pairs, 2):
        d = z-s
        if s+2*d not in pairs or s+3*d not in pairs:
            continue
        pp = tuple(pairs[s+k*d] for k in range(4))
        I = sorted({i for ij in pp for i in ij})
        if exceptional_possible(I, u, v):
            tally["exception realizable"] += 1
            continue
        m = sum(1 << i for i in I)
        tally["forbidden witnesses"] += 1
        cert.setdefault(m, (u,v,c,s,d,pp))

control = sum(1 << i for i in (0,3,7,15,21,30,35,39))
print("nondegenerate lines by number of pair points:", sorted(Counter(map(len, lines.values())).items()))
print("witnesses:", dict(tally))
print("unique forbidden unions by (size, already contains four-AP):",
      sorted(Counter((m.bit_count(),has_ap(m)) for m in cert).items()))
print("control (u,v,c,first sum,sum step,pairs):", cert[control])
for m in sorted((m for m in cert if not has_ap(m)), key=lambda m:(m.bit_count(),m))[:4]:
    print("AP-free example:", [i for i in range(57) if m>>i&1], cert[m])

out = Path(tempfile.mkdtemp(prefix="pair_projection_", dir="."))
(out/"lines.json").write_text(json.dumps([[list(key),pts] for key,pts in lines.items()]))
(out/"ap.json").write_text(json.dumps([[m,w] for m,w in cert.items()]))
print("artifact directory:", str(out))
```
