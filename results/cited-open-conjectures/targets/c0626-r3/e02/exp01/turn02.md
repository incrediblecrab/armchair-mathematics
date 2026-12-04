```python
from itertools import product, permutations
from collections import Counter
import numpy as np

V = range(9)
add = [[3*((a//3+b//3)%3)+(a%3+b%3)%3 for b in V] for a in V]
neg = [add[a][a] for a in V]
shift = [[sum(1 << add[a][b] for b in V if m >> b & 1)
          for m in range(512)] for a in V]

# The seven four-singleton binary zero sums are the rows of M:
# singleton x is used in row q iff dot(q,x)=1.
M = np.array([[(q & x).bit_count()%2 for x in range(1,8)]
              for q in range(1,8)], dtype=int)
I = np.eye(7, dtype=int)
inv = (M.T @ (2*I - np.ones((7,7), dtype=int))) % 3
assert np.array_equal((M @ inv)%3, I)
gl = []
for a,b,c in permutations(range(1,8), 3):
    if c == a^b: continue
    gl.append(tuple(((a if x&1 else 0) ^ (b if x&2 else 0) ^
                     (c if x&4 else 0))-1 for x in range(1,8)))
assert len(set(gl)) == 168

def extend(R,b,a):
    # Tag each term with 1 in an extra C2: a nonempty tagged zero
    # is exactly a nonempty even-length zero in the original group.
    t = 8+b
    if R[t] >> neg[a] & 1:
        return None
    s = shift[a]
    return tuple(R[i] | s[R[i^t]] for i in range(16))

for P in [(1,1,3), (1,3,4)]:
    # Remove the five zero-sum pairs. Any even zero in the remaining
    # 13 terms has length 2..12 and can be padded to exactly 12.
    subset = {0}
    for v in P:
        subset |= {add[v][a] for a in subset}
    holes = [a for a in V if neg[a] not in subset]
    options = [[(b,a,z) for b in range(8) for a in V for z in range(a,9)
                if add[a][z] == v] for v in P]
    seen = set()
    counts = Counter()
    samples = []

    def search(depth,R,path):
        counts[depth] += 1
        if depth == 3:
            if len(samples) < 3: samples.append((single,path))
            return
        for opt in options[depth]:
            if depth and P[depth] == P[depth-1] and opt < path[-1]:
                continue
            b,a,z = opt
            r = extend(R,b,a)
            if r is not None:
                r = extend(r,b,z)
                if r is not None:
                    search(depth+1,r,path+(opt,))

    for qsum in product(holes, repeat=7):
        if qsum in seen: continue
        seen.update(tuple(qsum[i] for i in p) for p in gl)
        q = np.array(qsum)
        single = tuple(map(int,3*((inv @ (q//3))%3)+(inv @ (q%3))%3))
        v = np.array(single)
        assert tuple(3*((M @ (v//3))%3)+(M @ (v%3))%3) == qsum
        R = (1,)+(0,)*15
        for b,a in enumerate(single,1):
            R = extend(R,b,a)
            assert R is not None
        search(0,R,())
    assert len(seen) == len(holes)**7
    print("nonzero pair sums",P,"quadrangle choices",holes,
          "labelled singleton assignments",len(seen),
          "zero-free prefixes at 0,1,2,3 special pairs",[counts[d] for d in range(4)],
          "surviving core samples",samples,flush=True)
```
