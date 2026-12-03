```python
from itertools import combinations
from functools import reduce
from operator import and_
import numpy as np

rows = (50, 81, 137, 517, 14, 323, 294, 780, 664, 240)
E = [(i, j) for i in range(10) for j in range(10) if rows[i] >> j & 1]
din = [sum(r >> j & 1 for r in rows) for j in range(10)]
H = [e for e in E if rows[e[0]].bit_count() > 3 and din[e[1]] > 3]
F = [e for e in E if e not in H]
core = [(5, 1), (7, 3), (8, 3), (9, 4)]
assert len(F) == 26 and set(core) <= set(H)
full = (1 << 20) - 1

# Independently enumerate private cuts, without SAT. Each viable (P,S,Q)
# describes a subcube of signings: every base arc permits one or both signs.
def cut_cubes(e):
    u, v = 2*e[0], 2*e[1]
    rest = [x for x in range(20) if x not in (u, v)]
    cubes, count = set(), 0
    for k in range(3):
        for sep in combinations(rest, k):
            alive = full ^ sum(1 << x for x in sep)
            p = np.array([1 << u], dtype=np.uint32)
            for x in rest:
                if x not in sep:
                    p = np.concatenate((p, p | (1 << x)))
            for i, j in H:
                # The designated sheet-0 arc may cross; its mate may not.
                check = 2 if (i, j) == e else 3
                p = p[(((p >> (2*i)) & ((alive ^ p) >> (2*j))) & check) == 0]
            for i, j in F:
                a = (p >> (2*i)) & 3
                b = ((alive ^ p) >> (2*j)) & 3
                # No bijection avoids P -> Q iff both sets are nonempty
                # and at least one of them contains both sheets.
                p = p[~(((a == 3) & (b != 0)) | ((a != 0) & (b == 3)))]
                if not p.size:
                    break
            if not p.size:
                continue
            ones = np.zeros_like(p)
            zeros = np.zeros_like(p)
            for n, (i, j) in enumerate(F):
                a = (p >> (2*i)) & 3
                b = ((alive ^ p) >> (2*j)) & 3
                straight_blocked = (a & b) != 0
                crossed_blocked = (((a << 1) | (a >> 1)) & b) != 0
                ones |= straight_blocked.astype(np.uint32) << n
                zeros |= crossed_blocked.astype(np.uint32) << n
            assert not np.any(ones & zeros)
            count += p.size
            cubes.update(zip(ones.tolist(), zeros.tolist()))
    return count, cubes

# Bit t of the result represents the signing given by the 26 bits of t
# in lexicographic free-arc order. OR the subcubes without double counting.
def signing_set(cubes):
    words = np.zeros((2,)*20, dtype=np.uint64)
    low = [sum(1 << t for t in range(64) if t >> n & 1) for n in range(6)]
    for ones, zeros in cubes:
        ix = tuple(1 if ones >> n & 1 else 0 if zeros >> n & 1 else slice(None)
                   for n in range(25, 5, -1))
        w = (1 << 64) - 1
        for n in range(6):
            if ones >> n & 1:
                w &= low[n]
            if zeros >> n & 1:
                w &= ~low[n]
        words[ix] |= np.uint64(w)
    return int.from_bytes(words.astype('<u8', copy=False).tobytes(), 'little')

sets = []
for e in core:
    count, cubes = cut_cubes(e)
    sets.append(signing_set(cubes))
    print(e, "viable cuts:", count, "distinct subcubes:", len(cubes),
          "signings admitting a cut:", sets[-1].bit_count(), flush=True)

for k in (2, 3, 4):
    for group in combinations(range(4), k):
        common = reduce(and_, (sets[i] for i in group))
        print(tuple(core[i] for i in group), "joint signings:", common.bit_count(),
              flush=True)
assert reduce(and_, sets) == 0
```
