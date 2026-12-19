```python
import itertools as I
import json
import shutil
import tempfile
from pathlib import Path
from collections import Counter
import numpy as np

work = Path(tempfile.mkdtemp(prefix="egz108-"))
print("workspace", work, "compiler", shutil.which("g++"), flush=True)
B = tuple(1 << i for i in range(6))
U = tuple(x for x in range(64) if x.bit_count() % 2 and x not in B)

def transforms(T):
    for i in range(5):
        a, b = 1 << i, 2 << i
        yield tuple(sorted(x ^ (a | b) if bool(x & a) != bool(x & b) else x for x in T))
    for j, v in enumerate(T):
        for a in B:
            if v & a:
                yield tuple(sorted(a if k == j else x ^ (a ^ v) if x & a else x
                                   for k, x in enumerate(T)))

seen = set()
reps = []
for T in I.combinations(U, 4):
    if T in seen:
        continue
    orbit = {T}
    todo = [T]
    while todo:
        for t in transforms(todo.pop()):
            if t not in orbit:
                orbit.add(t)
                todo.append(t)
    seen.update(orbit)
    if np.bitwise_xor.reduce(B + T) != 0:
        reps.append(T)
assert len(seen) == 14950

def xor_table(cols):
    t = [0]
    for v in cols:
        t += [x ^ v for x in t]
    return t

gl = np.array([t for basis in I.permutations(range(1,16), 4)
               if len(set(t := xor_table(basis))) == 16], dtype=np.uint8)
templates = []
hist = Counter()
for T in reps:
    P = B + T
    cols = [sum(1 << j for j, x in enumerate(T) if x & a) for a in B] + [1,2,4,8]
    aut = gl[np.all(np.sort(gl[:,cols], axis=1) == np.sort(cols), axis=1)]
    used = set()
    for M in I.combinations(range(10), 2):
        canon = min(int(x)*16+int(y) for x,y in np.sort(aut[:,[cols[i] for i in M]],axis=1))
        if canon in used:
            continue
        used.add(canon)
        H = [i for i in range(10) if i not in M]
        bas = []
        span = [0]
        for i in H + list(M):
            if P[i] not in span:
                bas.append(i)
                span += [s ^ P[i] for s in span]
        assert len(bas) == 6
        ix = bas + [i for i in H + list(M) if i not in bas]
        p = [span.index(P[i]) for i in ix]
        med = [j for j,i in enumerate(ix) if i in M]
        templates.append((p,med))
        hist[sum(i<6 for i in med)] += 1
(work/"templates.json").write_text(json.dumps(templates))
print("unmarked rank-five ten-point orbits with nonzero xor:", len(reps))
print("marked orbits by number of media in chosen affine basis:", sorted(hist.items()))
print("total", len(templates))
```
