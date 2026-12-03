```python
from collections import Counter
import numpy as np

N = 21
FULL = (1 << N) - 1
L = (0, 1, 3)
minusL = {(-x) % 7 for x in L}

def bit(x, y):
    return 1 << ((15*x + 7*y) % N)

def rot(a, t):
    return ((a << t) & FULL) | (a >> (N-t))

def block(u, v):
    rows = (set(range(7)) - {u}, set(L), minusL | {v})
    return sum(bit(x, y) for y, row in enumerate(rows) for x in row)

def nested(outer_sign, inner_sign, panel):
    inner = [sum(bit(i + inner_sign*j, panel) for j in L) for i in range(7)]
    ws = []
    for i in range(7):
        line = {(i + outer_sign*j) % 7 for j in L}
        mask = sum(bit(x, 0) for x in line)
        if 0 not in line:
            ws.append(mask)
        else:
            ws.extend((mask ^ bit(0, 0)) | w for w in inner)
    assert len(set(ws)) == 25 and all(a & b for a in ws for b in ws)
    return ws

def placement_weights(D):
    # Enumerate P(H) for H in the unshifted star, doubling once per point of D.
    translates = [rot(D, t) for t in range(N)]
    ps = np.array([FULL], dtype=np.uint32)
    for z in range(N):
        if D & (1 << z):
            p = sum(1 << t for t, Dt in enumerate(translates) if Dt & (1 << z))
            ps = np.concatenate((ps, ps & p))
    assert len(ps) == 8192 and np.all(ps & 1)
    p0, w0 = np.unique(ps, return_counts=True)
    # Each placement type containing t is wholly inside star t, so its
    # multiplicity is copied, not added, on rotating the base-star table.
    copies = np.concatenate([rot(p0, t) for t in range(N)])
    p, first, inv = np.unique(copies, return_index=True, return_inverse=True)
    w = w0[first % len(w0)]
    assert np.array_equal(w[inv], np.tile(w0, N))
    return p, w

systems = {(o, i, h): nested(o, i, h)
           for o in (-1, 1) for i in (-1, 1) for h in (1, 2)}
records = []
for u in range(7):
    for v in sorted(set(range(7)) - minusL):
        D = block(u, v)
        p, w = placement_weights(D)
        stars = [(p & (1 << t)) != 0 for t in range(N)]
        assert all(w[s].sum() == 8192 for s in stars)
        private = int(w[p == 1].sum())
        assert all(w[p == (1 << t)].sum() == private for t in range(N))
        for (o, i, h), ws in systems.items():
            inside = np.zeros(len(p), dtype=bool)
            for a in ws:
                inside |= (p & a) == a
            k = int(w[inside].sum())
            for t, s in enumerate(stars):
                outside = k - int(w[inside & s].sum())
                # Every private star hole is incompatible with every outside
                # hole and is absent from K (all its generators have size >=3).
                records.append((outside-private, outside, private, k, u, v, o, i, h, t))

print("Record layout: (outside-private, |K-S|, private, |K|, u,v,outer_sign,inner_sign,panel,star_CRT_shift)")
for o in (-1, 1):
    for i in (-1, 1):
        for h in (1, 2):
            r = [a for a in records if a[6:9] == (o, i, h)]
            print((o,i,h), "cases", len(r), "max |K|", max(a[3] for a in r),
                  "cases requiring more matching", sum(a[0] > 0 for a in r),
                  "worst margin record", max(r))
pending = [a for a in records if a[0] > 0]
print("Total", len(records), "saturated by private-hole matching", len(records)-len(pending))
print("Private range", (min(a[2] for a in records), max(a[2] for a in records)),
      "outside range", (min(a[1] for a in records), max(a[1] for a in records)))
print("Largest pending deficits:", sorted(pending, reverse=True)[:8])
```
