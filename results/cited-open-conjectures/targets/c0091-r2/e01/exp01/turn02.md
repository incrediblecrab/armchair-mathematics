```python
from itertools import combinations, product
from functools import lru_cache
from collections import defaultdict, Counter
import numpy as np

J = range(5)
W = [w for w in product(range(4), repeat=5)
     if all(w[j] != w[(j+1) % 5] for j in J)]
A = np.array(W)
n = len(W)
full = (1 << n) - 1
def canon(w):
    names = list(dict.fromkeys(w))
    return tuple(names.index(x) for x in w)
roots = [i for i,w in enumerate(W) if canon(w) == w]
assert n == 240 and len(roots) == 10

def endpoint(j,k):
    a, b = A[:, (j-1)%5, None], A[:, (j+1)%5, None]
    c = A[None, :, k]
    return np.where(a == b, c != a, (c == a) | (c == b))

domains = list(combinations(J,2)) + list(combinations(J,3))
trans = defaultdict(list)
rows, caps = [], []
for d in domains:
    for img in product(*[((j-1)%5,(j+1)%5) for j in d]):
        if len(set(img)) != len(d):
            continue
        dest = tuple(j for j in J if j not in img)
        m = np.ones((n,n), dtype=bool)
        for j,k in zip(d,img):
            m &= (A[:,j,None] != A[None,:,k]) & endpoint(j,k) & endpoint(k,j).T
        r = tuple(int.from_bytes(v.tobytes(), 'little')
                  for v in np.packbits(m,axis=1,bitorder='little'))
        cap = int.from_bytes(np.packbits(m.any(axis=0),bitorder='little').tobytes(),'little')
        trans[d].append((len(rows),dest))
        rows.append(r)
        caps.append(cap)
print("seams",len(rows),"minimum nonempty rows/columns",
      min(sum(bool(v) for v in r) for r in rows),min(c.bit_count() for c in caps))

@lru_cache(maxsize=160000)
def step(k,s):
    out, cap, r = 0, caps[k], rows[k]
    while s and out != cap:
        b = s & -s
        out |= r[b.bit_length()-1]
        s ^= b
    return out

# At fixed length and terminal domain, each mask is the exact set
# reachable along one seam sequence. For universal lower bounds we
# need only inclusion-minimal masks: every next transfer is monotone.
def minimal(values):
    out = []
    for s in sorted(values,key=lambda v:(v.bit_count(),v)):
        if not any((a & s) == a for a in out):
            out.append(s)
    return tuple(out)

def signature(layer):
    return tuple(sorted(layer.items()))

for start in [(0,1),(0,2)]:
    path_counts = {start:1}
    totals = []
    for t in range(1,9):
        nxt = Counter()
        for d,count in path_counts.items():
            for _,e in trans[d]:
                nxt[e] += count
        path_counts = nxt
        totals.append((sum(nxt.values()),nxt[start]))
    print("start",start,"(all paths, closed paths) at lengths 1..8",totals)
    for i in roots:
        bit = 1 << i
        layer = {start:(bit,)}
        seen = {signature(layer):0}
        mins, bad = [], []
        cycle = None
        for t in range(1,15):
            raw = defaultdict(set)
            for d,states in layer.items():
                for k,e in trans[d]:
                    raw[e].update(step(k,s) for s in states)
            layer = {e:minimal(ss) for e,ss in raw.items()}
            mins.append(min(s.bit_count() for ss in layer.values() for s in ss))
            if any(not (s & bit) for s in layer.get(start,())):
                bad.append(t)
            sig = signature(layer)
            if sig in seen:
                cycle = (seen[sig],t)
                break
            seen[sig] = t
        print("root", ''.join(map(str,W[i])), "min reachable by length",mins,
              "failed return lengths",bad,"equal layers",cycle,flush=True)
```
