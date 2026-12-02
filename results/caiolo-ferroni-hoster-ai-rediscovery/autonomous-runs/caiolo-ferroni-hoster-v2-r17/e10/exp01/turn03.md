```python
from pathlib import Path
import sys
from time import monotonic
work = Path("/tmp/dualchow_q4_b3ca94g4")
sys.path.insert(0, str(work))
from qsearch import Engine, FixedFull, mask, rootcount
from fractions import Fraction
from itertools import product
from collections import Counter
import numpy as np

start = monotonic()
P = np.array(list(product(range(3), repeat=3)), dtype=np.int16)
place = np.array([9, 3, 1], dtype=np.int16)
M = np.array(list(product(range(3), repeat=9)), dtype=np.int16).reshape(-1, 3, 3)
det = (np.cross(M[:,0], M[:,1])*M[:,2]).sum(axis=1)
M = M[det % 3 != 0]
assert len(M) == 11232
linear = ((P @ M) % 3) @ place
trans = ((P[:,None,:] + P[None,:,:]) % 3) @ place

def tables(perms):
    out = []
    for lo in range(0, 27, 7):
        a = np.zeros((1 << min(7, 27-lo), len(perms)), dtype=np.int32)
        for i in range(1, len(a)):
            b = i & -i
            a[i] = a[i-b] | (np.int32(1) << perms[:,lo+b.bit_length()-1].astype(np.int32))
        out.append(a)
    return out

def affine_orbits(perms):
    gl, tr = tables(perms), tables(trans)
    buf = bytearray(1 << 27)
    used = np.frombuffer(buf, dtype=np.uint8)
    reps = []
    t = 0
    while t >= 0:
        shifts = np.zeros(27, dtype=np.int32)
        for i, a in enumerate(tr):
            shifts |= a[(t >> (7*i)) & 127]
        orbit = np.zeros((27, len(perms)), dtype=np.int32)
        for i, a in enumerate(gl):
            orbit |= a[(shifts >> (7*i)) & 127]
        stab = int(np.count_nonzero(orbit == t))
        size, rem = divmod(27*len(perms), stab)
        assert not rem
        reps.append((t, size))
        used[orbit] = 1
        t = buf.find(b"\0", t+1)
    assert sum(s for t,s in reps) == 1 << 27
    return reps

reps = affine_orbits(linear)
np.save(work/"aff3orbits.npy", np.array(reps, dtype=np.int64))
print("AGL(3,3) subset orbits by size:",
      sorted(Counter(t.bit_count() for t,s in reps).items()),
      "total", len(reps), "elapsed seconds", int(monotonic()-start), flush=True)

E = Engine()
g = E.geo[4]
plane = mask(i for i,v in enumerate(g.P) if v[0] == 0)
assert plane == (1 << 13)-1
assert g.P[13:] == [(1,)+tuple(map(int,w)) for w in P]
C = FixedFull(E, plane)
hist = [Counter() for _ in range(11)]
seen = [set() for _ in hist]
best = None
by_size = {}
for t, multiplicity in reps:
    if not t:
        continue
    rec = C.get(t << 13)
    for k in range(2,13):
        p = E.gamma(rec.H[k], k+4)
        if p not in seen[k-2]:
            d,z = rootcount(p)
            hist[k-2][(len(p)-1,d,z)] += 1
            if z != d:
                print("CANDIDATE: q, rank, full mask, thin mask, gamma, square-free degree, negative roots:",
                      3,k+4,plane,t<<13,p,d,z,flush=True)
                raise SystemExit
            seen[k-2].add(p)
        if k == 2:
            a,b,c = p
            row = (Fraction(4*a*c,b*b), t, multiplicity, p)
            by_size[t.bit_count()] = max(by_size.get(t.bit_count(), row), row)
            if best is None or row > best:
                best = row
print("ternary full plane; arbitrary nonempty affine thin set; labelled for fixed plane, orbits:",
      sum(s for t,s in reps if t),len(reps)-1)
print("rank 6..16: (gamma degree, square-free degree, negative roots) -> distinct gamma:",
      [dict(h) for h in hist])
print("rank-6 maximum (4AC/B^2, affine thin mask, affine orbit size, gamma):",best)
print("maximum by selected affine sizes:",
      [(w,by_size[w][0]) for w in (1,3,6,9,12,15,18,21,24,27)],
      "elapsed seconds",int(monotonic()-start),flush=True)
```
