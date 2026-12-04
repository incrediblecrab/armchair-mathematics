```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

start = time.monotonic()
g = np.arange(1024, dtype=np.int16)
u, v = g[:, None], g[None, :]
add = ((u ^ v) & 512) | sum(
    ((((u >> s) + (v >> s)) & 7) << s) for s in (0, 3, 6)
)
neg = (g & 512) | sum((((-(g >> s)) & 7) << s) for s in (0, 3, 6))
x = np.indices((8, 8, 8)).reshape(3, -1)
w = np.array([math.comb(7, j) for j in range(8)], dtype=np.int64)
base = np.zeros((25, 2, 8, 8, 8), dtype=np.int64)
base[x.sum(0), 0, x[0], x[1], x[2]] = w[x].prod(0)
perms = list(it.permutations(range(3)))

def run():
    seen = set()
    core = Counter()
    stages = [0]*5
    max_per_core = [0]*5
    reps = 0
    for E in range(512):
        A = np.array([[int(i != j) + 4*((E >> (3*i+j)) & 1)
                       for j in range(3)] for i in range(3)])
        for b in range(8):
            if (E,b) in seen:
                continue
            orbit = {(sum(((E >> (3*p[i]+p[j])) & 1) << (3*i+j)
                          for i in range(3) for j in range(3)),
                      sum(((b >> p[j]) & 1) << j for j in range(3)))
                     for p in perms}
            assert not seen.intersection(orbit)
            seen.update(orbit)
            mult = len(orbit)
            reps += 1
            F = base.copy()
            for j in range(3):
                shift = ((b >> j) & 1, *map(int, A[:,j]))
                for _ in range(7):
                    F[1:] += np.roll(F[:-1], shift, axis=(1,2,3,4))
            F = F.reshape(25,1024)
            assert F[24].sum() == math.comb(42,24)
            hit = (bool(F[8,0]), bool(F[24,0]))
            core[hit] += mult
            if any(hit):
                continue
            ok = [((F[8-j,neg] == 0) & (F[24-j,neg] == 0))
                  for j in range(5)]
            V = np.flatnonzero(ok[1]).tolist()
            counts = [1,len(V),0,0,0]
            if V:
                sums = add[:,V]
                def rows(j):
                    packed = np.packbits(ok[j][sums], axis=1, bitorder="little")
                    return [int.from_bytes(r.tobytes(),"little") for r in packed]
                p2,p3,p4 = map(rows,(2,3,4))
                for i,a in enumerate(V):
                    bb = p2[a] & (-1 << i)
                    counts[2] += bb.bit_count()
                    while bb:
                        bit = bb & -bb
                        h = V[bit.bit_length()-1]
                        ah = int(add[a,h])
                        cc = bb & p2[h] & p3[ah]
                        bb ^= bit
                        counts[3] += cc.bit_count()
                        while cc:
                            bit = cc & -cc
                            c = V[bit.bit_length()-1]
                            dd = (cc & p2[c] & p3[add[a,c]] & p3[add[h,c]]
                                  & p4[add[ah,c]])
                            cc ^= bit
                            if dd:
                                d = V[(dd & -dd).bit_length()-1]
                                R = [a,h,c,d]
                                subsets = [(0,0)]
                                for z in R:
                                    subsets += [(m+1,int(add[t,z])) for m,t in subsets]
                                certificate = [sum(int(F[T-m,neg[t]]) for m,t in subsets)
                                               for T in (8,24)]
                                print("CANDIDATE A rows",A.tolist(),"short bits",
                                      [(b>>j)&1 for j in range(3)],
                                      "R as (x,y,z,short)",
                                      [((z>>6)&7,(z>>3)&7,z&7,z>>9) for z in R],
                                      "indexed N8,N24",certificate,flush=True)
                                assert certificate == [0,0]
                                return
            for j,n in enumerate(counts):
                stages[j] += mult*n
                max_per_core[j] = max(max_per_core[j],n)
    assert len(seen) == sum(core.values()) == 4096
    print("singular labelled cores by (hits 8,hits 24):",dict(core))
    print("permutation representatives:",reps,
          "labelled core + unordered extension counts at depths 0..4:",stages,
          "max per core:",max_per_core,"seconds:",round(time.monotonic()-start,2))

run()
```
