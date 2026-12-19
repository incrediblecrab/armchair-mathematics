```python
import numpy as np
from collections import defaultdict

p = 4**np.arange(5)
G = (np.arange(1024)[:, None] // p) % 4
add = (((G[:, None, :] + G[None, :, :]) % 4) @ p).astype(np.int16)
orbits = defaultdict(list)

for w in (2, 4):
    m = (np.arange(5) < w).astype(int)
    for u in range(32):
        v = m + 2*((u >> np.arange(5)) & 1)
        # Unique augmented relation with coefficient 1 at the seventh packet.
        a = np.r_[v.sum()-1, -v, 1] % 4
        key = min(tuple(sorted(map(int, a))), tuple(sorted(map(int, (-a) % 4))))
        orbits[key].append((w, u, int(v @ p)))

print("normalized lifts:", sum(map(len, orbits.values())), "relation orbits:", len(orbits))
print("w u orbit | packet N4>0,N20>0 | holes at j=0..14 | singleton domain before/after lookahead")
for key, lifts in sorted(orbits.items()):
    w, u, vid = lifts[0]
    v = G[vid]
    t = np.arange(4)[:, None]
    base = t + ((-G[None, :, :] - t[:, :, None]*v) % 4).sum(axis=2)
    def hit(j, L):
        return ((0 <= L-j-base) & (L-j-base <= 3)).any(axis=0)
    miss = np.array([~(hit(j, 4) | hit(j, 20)) for j in range(15)])
    h4, h20 = bool(hit(0, 4)[0]), bool(hit(0, 20)[0])
    header = (w, u, len(lifts))
    if h4 or h20 or not miss.any(axis=1).all():
        print(*header, "|", int(h4), int(h20), "|", miss.sum(axis=1).tolist(), "| stopped")
        continue
    dom = np.flatnonzero(miss[1])
    dom = dom[~np.isin(dom, [0, *p, vid])]
    n = len(dom)
    # After fixing x, an arbitrary j of the other 13 extras must have
    # a sum y missing both without x and with x.
    for j in sorted(range(1, 14), key=lambda j: int(miss[j].sum())):
        y = np.flatnonzero(miss[j])
        dom = dom[miss[j+1][add[np.ix_(dom, y)]].any(axis=1)]
        if not len(dom):
            break
    print(*header, "| 0 0 |", miss.sum(axis=1).tolist(), "|", n, len(dom))
```
