```python
from collections import Counter
import tempfile
import numpy as np

with np.load("/tmp/egz80-even-rbfe0824.npz", allow_pickle=False) as f:
    even = f["surv"]
I = np.arange(32, dtype=np.uint8)
bits = ((I[:, None] >> np.arange(5)) & 1).astype(np.uint8)
weights = 1 << np.arange(5)
pc = bits.sum(axis=1).astype(np.int16)
s = pc[:, None] + 2*pc[None, :]
r = s + 4*pc[31 ^ (I[:, None] | I[None, :])]
xor = I[:, None] ^ I[None, :]
xs, xr = s[:, None, :], r[:, None, :]

# At a=1, the image short coordinate is u. Testing a=3 is redundant:
# complementation in a zero-sum atom maps lengths j at x to 79-j at -x.
records = []
stats = Counter()
hist = Counter()
last = None
for row in even:
    cols, m, c0 = tuple(map(int, row[:5])), int(row[5]), int(row[6])
    if cols != last:
        bp = bits @ bits[list(cols)]
        q = ((bp & 1) @ weights).astype(np.uint8)
        carry = (((bp >> 1) & 1) @ weights).astype(np.uint8)
        high = carry[:, None, None] ^ I[None, :, None] ^ q[None, None, :]
        ys, yr = s[q[:, None, None], high], r[q[:, None, None], high]
        g0 = ~((xs == yr) | (xr == ys)).any(axis=2)
        g0[0, 1:] = False
        g2 = ~((xs == yr-1) | (xr-1 == ys)).any(axis=2)
        last = cols
    E = g0 & g2[:, I ^ c0]
    # At a=1 the low bits become q^c0. In destination high bits the
    # free offset is Hp ^ c1, in addition to the carry q & c0.
    low1 = (q ^ c0)[:, None, None]
    high1 = high ^ (q & c0)[:, None, None]
    ys, yr = s[low1, high1], r[low1, high1]
    for u in (1, 3):
        X = (1 + 4*xs, -4 + 4*xr)
        Y = (u + 4*ys, u-5 + 4*yr)
        bad = np.zeros_like(ys, dtype=bool)
        for j in X:
            for k in Y:
                bad |= np.abs(j-k) == 1
        g1 = ~bad.any(axis=2)
        # J[c1,p,h] enforces all tested lengths with Hp=h.
        J = E[None, :, :] & g1[:, xor].transpose(1, 0, 2)
        viable = np.flatnonzero(J.any(axis=2).all(axis=1))
        stats[u, "even inputs"] += m
        stats[u, "inputs admitting c1"] += m * bool(len(viable))
        stats[u, "jointly nonempty per-p domains"] += m * len(viable)
        for c1 in viable:
            sizes = J[c1].sum(axis=1)
            hist[u, int(sizes[1:].min())] += m
            records.append((*cols, m, c0, u, int(c1)))
print("counts by short multiplier and stage:", sorted(stats.items()))
print("minimum nonzero-p domain size histogram:", sorted(hist.items()))
with tempfile.NamedTemporaryFile(prefix="egz80-joint-", suffix=".npz", delete=False) as f:
    np.savez_compressed(f, records=np.asarray(records,dtype=np.int16).reshape(-1,9))
    print("orbit records:", len(records), "checkpoint:", f.name)
```
