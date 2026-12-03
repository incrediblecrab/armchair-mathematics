```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import permutations
import numpy as np
import pickle

work = Path(mkdtemp(prefix="fiber42_"))
print("workspace", work, flush=True)

# Generate six-point antichains up to relabeling by one-member extensions.
n = 6
N = 1 << n
perms = np.array([[sum(1 << p[i] for i in range(n) if a >> i & 1)
                   for p in permutations(range(n))] for a in range(N)], dtype=np.uint64)
images = np.left_shift(np.uint64(1), perms)
down = [sum(1 << b for b in range(N) if b & a == b) for a in range(N)]
up = [sum(1 << b for b in range(N) if b & a == a) for a in range(N)]
front = {0: np.zeros(images.shape[1], dtype=np.uint64)}
reps = []
while front:
    reps.extend(front)
    new = {}
    for g, orbit in front.items():
        allowed = (1 << N) - 1
        members = g
        while members:
            bit = members & -members
            a = bit.bit_length() - 1
            allowed &= ~(down[a] | up[a])
            members -= bit
        while allowed:
            bit = allowed & -allowed
            a = bit.bit_length() - 1
            allowed -= bit
            vals = orbit | images[a]
            key = int(vals.min())
            if key not in new:
                # The orbit array must use the labeling of its dictionary key.
                v = np.zeros(images.shape[1], dtype=np.uint64)
                h = key
                while h:
                    b = h & -h
                    v |= images[b.bit_length() - 1]
                    h -= b
                new[key] = v
    front = new
assert len(reps) == 16353
print("six-point types", len(reps), flush=True)

def bits(g):
    while g:
        bit = g & -g
        yield bit.bit_length() - 1
        g -= bit

# For S in a six-face, record shattering, the two chain capacities, and
# whether a member contains the complement of S or is contained in S.
cells = [[sum(1 << a for a in range(N) if a & S == t)
          for t in range(N) if t & S == t] for S in range(N)]
flags = np.zeros((len(reps), 64, 5), dtype=np.uint8)
for i, g in enumerate(reps):
    d = u = 0
    for a in bits(g):
        d |= down[a]
        u |= up[a]
    for S, c in enumerate(cells):
        flags[i, S] = (all(g & v for v in c),
                       min(4, min((v & ~d).bit_count() for v in c)),
                       min(4, min((v & ~u).bit_count() for v in c)),
                       d >> (63 ^ S) & 1, u >> S & 1)
with (work / "base.pkl").open("wb") as f:
    pickle.dump((reps, flags), f, protocol=5)

# Direct trace certificate for a compatible, pinned pair, also serving
# as a check on the orientation of containment and complement in m.
V, X, B = 511, 15, 240
L = [a for a in range(512) if a.bit_count() == 5 and a & B != B] + [B]
U = [a for a in range(512) if a.bit_count() == 4 and a != B]
def profile(H):
    shattered = {s for s in range(512)
                 if len({a & s for a in H}) == 1 << s.bit_count()}
    h = [sum(s.bit_count() == j for s in shattered) for j in range(5)]
    return shattered, h, sum(x*y for x,y in zip((252,224,189,144,84),h))-252*len(H)
def anti(H):
    return not any(a != b and a & b == a for a in H for b in H)
assert anti(L) and anti(U) and not any(a & b == a for a in L for b in U)
l, hl, dl = profile(L)
u, hu, du = profile(U)
marked = sorted(s for s in l & u if s.bit_count() == 4
                and not any(a & (V ^ s) == V ^ s for a in L))
assert X in marked
print("pinned calibration",
      dict(sizes=(len(L),len(U)), hL=hl, hU=hu, D=(dl,du),
           marked=marked, margin=dl+du-42*len(marked)))
```
