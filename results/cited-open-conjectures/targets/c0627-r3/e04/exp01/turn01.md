```python
import itertools, random
from collections import Counter
import numpy as np

rng = random.Random(160606)
bits = np.array([[(m >> i) & 1 for i in range(6)] for m in range(64)], dtype=np.int32)
pack = bits @ np.array([16**i for i in range(6)], dtype=np.int32)
wt = np.array([i.bit_count() for i in range(4096)], dtype=np.int8)
lut = np.array([(i & 1) | ((i >> 3) & 2) | ((i >> 6) & 4)
                for i in range(4096)], dtype=np.int16)

def parity(s):
    return lut[s & 4095] | (lut[(s >> 12) & 4095] << 3)

def heavy_screen(H):
    h = pack[list(H)]
    s = ((bits @ h[:6])[None, :] + (bits @ h[6:])[:, None]).ravel()
    syn = parity(s)
    groups = {}
    exact = np.full((64, 13), -1, dtype=np.int16)
    exact[syn, wt] = np.arange(4096, dtype=np.int16)
    def solve(d, t, target):
        if not 0 <= t <= 12*(d-1):
            return None
        a = int(parity(target))
        if d == 2:
            b = int(exact[a, t])
            return None if b < 0 else [b]
        if a not in groups:
            groups[a] = np.flatnonzero(syn == a)
        m = groups[a]
        u = t - wt[m].astype(np.int32)
        ok = (u >= 0) & ((u & 1) == 0) & (u <= 12*(d-2))
        m, u = m[ok], u[ok] // 2
        # The sentinel bit in each 5-bit lane would not fit in the
        # 4-bit packing. Subtract nibblewise via complemented digits:
        # target - s == target + (15-s) + 1 in each coordinate.
        # Split alternate nibbles to prevent inter-coordinate borrowing.
        lo, hi = 0x0f0f0f, 0xf0f0f0
        diff = ((((target & lo) + 0x101010 - (s[m] & lo)) & lo)
                | (((target & hi) + 0x1010100 - (s[m] & hi)) & hi))
        half = (diff >> 1) & 0x777777
        if d == 4:
            b = exact[parity(half), u]
            hit = np.flatnonzero(b >= 0)
            if hit.size:
                j = hit[0]
                return [int(m[j]), int(b[j])]
        else:
            for b, v, z in zip(m, u, half):
                tail = solve(d//2, int(v), int(z))
                if tail is not None:
                    return [int(b)] + tail
        return None
    for d in (2, 4, 8, 16):
        ans = solve(d, 6*d, 0)
        if ans is not None:
            x = [sum(((b >> i) & 1) << j for j, b in enumerate(ans))*(16//d)
                 for i in range(12)]
            assert sum(x) == 96 and max(x) <= 15
            assert np.all((np.array(x) @ bits[list(H)]) % 16 == 0)
            return d, x
    return 0, None

e = [1 << i for i in range(6)]
frame = [0] + e
chain = [(1 << i)-1 for i in range(7)]
edges = [a+b for a,b in itertools.combinations(e,2)]
local = [v for v in range(64) if v not in chain and min((v^c).bit_count() for c in chain) == 1]
def family(name):
    if name == 'uniform':
        return rng.sample(range(64), 12)
    if name == 'two_apices':
        return rng.sample(range(16), 10) + [16, 32]
    if name == 'frame_edges':
        return frame + rng.sample(edges, 5)
    if name == 'near_chain':
        return chain + rng.sample(local, 5)
    if name == 'sparse_rows':
        rows = [set(rng.sample(range(12), rng.choice((2, 3, 3, 4, 5)))) for _ in range(6)]
        return [sum((i in row) << j for j,row in enumerate(rows)) for i in range(12)]

for name, trials in [('uniform', 12000), ('two_apices', 8008), ('frame_edges', 3003),
                     ('near_chain', 6000), ('sparse_rows', 2500)]:
    seen, count, survivors = set(), Counter(), []
    if name == 'two_apices':
        stream = (list(c)+[16,32] for c in itertools.combinations(range(16),10))
    elif name == 'frame_edges':
        stream = (frame+list(c) for c in itertools.combinations(edges,5))
    else:
        stream = (family(name) for _ in itertools.count())
    for H in stream:
        H = tuple(sorted(H))
        if len(set(H)) != 12 or H in seen:
            continue
        seen.add(H)
        d, x = heavy_screen(H)
        count[d] += 1
        if d == 0 and len(survivors) < 8:
            survivors.append(H)
        if len(seen) == trials:
            break
    print(name, 'first successful d (0 = no heavy witness):', dict(sorted(count.items())),
          'surviving examples:', survivors, flush=True)
```
