```python
import itertools as it
import json
import tempfile
from pathlib import Path
from functools import lru_cache
import numpy as np

work = Path(tempfile.mkdtemp(prefix="egz-ten-pairs-"))
print("work directory:", work, flush=True)

@lru_cache(None)
def digits(c):
    return np.array(list(it.product(range(3), repeat=c)), dtype=np.int16).reshape(3**c, c)

def admissible(E):
    # The core is two copies of [I | E] in affine barycentric coordinates.
    # An occupancy vector gives a zero block of length divisible by 3
    # precisely when it is (-Ez mod 3, z), with digits in {0,1,2}.
    r, c = len(E), len(E[0])
    z = digits(c)
    b = (-z @ np.array(E, dtype=np.int16).T) % 3
    lengths = b.sum(axis=1) + z.sum(axis=1)
    if np.any(lengths == 15):
        return False
    if np.any(lengths == 3):
        q = np.concatenate((b, z), axis=1)
        small = q[(lengths == 3) | (lengths == 6)]
        for t in q[lengths == 3]:
            if np.any(np.all(small + t <= 2, axis=1)):
                return False
    return True

def normalize(E):
    # Quotient by permutations of the distinguished basis and of the extras.
    r, c = len(E), len(E[0])
    T = tuple(zip(*E)) if c <= r else E
    groups = {}
    for row in T:
        groups.setdefault((row.count(1), row.count(2)), []).append(row)
    choices = [tuple(set(it.permutations(groups[k]))) for k in sorted(groups)]
    best = None
    for blocks in it.product(*choices):
        a = tuple(it.chain.from_iterable(blocks))
        key = tuple(sorted(zip(*a)))
        if best is None or key < best:
            best = key
    return best if c <= r else tuple(zip(*best))

def orbit(E, seen):
    pending = [E]
    seen.add(E)
    while pending:
        A = pending.pop()
        r, c = len(A), len(A[0])
        for i, row in enumerate(A):
            if i and row == A[i-1]:
                continue
            for j, s in enumerate(row):
                if not s:
                    continue
                # Exchange basis element i with nonbasis column j.
                t = tuple(s * (1 if k == j else row[k]) % 3 for k in range(c))
                B = tuple(t if h == i else
                          tuple(((0 if k == j else a[k]) - a[j]*t[k]) % 3
                                for k in range(c))
                          for h, a in enumerate(A))
                B = normalize(B)
                if B not in seen:
                    seen.add(B)
                    pending.append(B)

def extensions(E):
    A = tuple(sorted(E))
    groups = [len(list(g)) for _, g in it.groupby(A)]
    choices = [it.combinations_with_replacement(range(3), n) for n in groups]
    for blocks in it.product(*choices):
        v = tuple(it.chain.from_iterable(blocks))
        if sum(v) % 3 == 1:
            yield tuple(row + (x,) for row, x in zip(A, v))

def getcores(d):
    r = d+1
    reps = [tuple(() for _ in range(r))]
    stages = []
    for m in range(r+1, 11):
        seen, tested, nxt = set(), set(), []
        for E in reps:
            for A in extensions(E):
                key = normalize(A)
                if key in seen or key in tested:
                    continue
                tested.add(key)
                if admissible(key):
                    nxt.append(key)
                    orbit(key, seen)
        reps = nxt
        stages.append(len(reps))
        if not reps:
            break
    us = []
    for E in reps:
        U = [0] + [3**i for i in range(d)]
        U += [sum(col[i]*3**(i-1) for i in range(1, r)) for col in zip(*E)]
        assert len(U) == 10
        us.append(U)
    return stages, us

allcores = {}
for d in range(8):
    stages, us = getcores(d)
    allcores[d] = us
    (work / "cores.json").write_text(json.dumps(allcores))
    print("affine dimension", d, "successive orbit counts", stages,
          "ten-pair survivors", len(us), flush=True)
```
