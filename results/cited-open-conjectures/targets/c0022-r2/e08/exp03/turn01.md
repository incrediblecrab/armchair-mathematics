```python
from collections import Counter
from itertools import product
import numpy as np

def bfs(adj, root_side, p):
    n = p**3
    seen = np.zeros((2, n), dtype=bool)
    seen[root_side, 0] = True
    front = np.array([0], dtype=np.intp)
    side = root_side
    layers = [(1, 0, 0)]  # (size, minimum inward count, maximum inward count)
    witness = None
    while front.size:
        hits = np.bincount(adj[side][front].ravel(), minlength=n)
        side ^= 1
        front = np.flatnonzero((hits != 0) & ~seen[side])
        if not front.size:
            break
        seen[side, front] = True
        c = hits[front]
        lo, hi = int(c.min()), int(c.max())
        if witness is None and lo != hi:
            def coords(i):
                x, yz = divmod(int(i), p*p)
                return (x, *divmod(yz, p))
            witness = (len(layers), side,
                       (coords(front[c.argmin()]), lo),
                       (coords(front[c.argmax()]), hi))
        layers.append((front.size, lo, hi))
    return layers, witness

survivors = []
for p in (5, 7, 11, 13, 17):
    q = np.arange(p**3, dtype=np.int64)[:, None]
    x, y, z = q // (p*p), (q // p) % p, q % p
    t = np.arange(p, dtype=np.int64)[None, :]
    t2, t3, t4 = t**2 % p, t**3 % p, t**4 % p
    xf, xr = (x+t) % p, (x-t) % p
    forward = (xf*p + (y+t2) % p)*p
    reverse = (xr*p + (y-t2) % p)*p
    zf, zr = z+x*t2, z-xr*t2
    failures, diameters = Counter(), Counter()
    connected = 0

    for a, b in product(range(p), repeat=2):
        f = (a*t3 + b*t4) % p
        adj = (forward + (zf+f) % p, reverse + (zr-f) % p)
        L, w = bfs(adj, 0, p)
        R, _ = bfs(adj, 1, p)
        if sum(s for s, _, _ in L) != 2*p**3 or sum(s for s, _, _ in R) != 2*p**3:
            failures["disconnected"] += 1
            continue
        connected += 1
        diameters[max(len(L), len(R))-1] += 1
        # The graph is bipartite and p-regular, so b_i=p-c_i and a_i=0.
        fail = next((i for i in range(max(len(L), len(R)))
                     if i >= min(len(L), len(R)) or L[i] != R[i]
                     or L[i][1] != L[i][2]), None)
        kind = ("quartic" if b else "special cubic" if 3*a % p in (1, 2)
                else "other b=0")
        failures[kind, fail] += 1
        if fail is None:
            survivors.append((p, a, b, [row[1] for row in L]))
        if p == 5 and (a, b) in {(0, 0), (0, 1), (2, 0), (4, 0)}:
            print("root=(identity,0); p,a,b =", (p,a,b),
                  "witness=(distance,part,(vertex,count),(vertex,count)):", w)
    print("p =", p, "connected =", connected, "of", p*p,
          "diameter frequencies =", dict(sorted(diameters.items())),
          "first failure by class =", dict(failures), flush=True)
print("Distance-regular survivors (p,a,b,inward array including c0):", survivors)
```
