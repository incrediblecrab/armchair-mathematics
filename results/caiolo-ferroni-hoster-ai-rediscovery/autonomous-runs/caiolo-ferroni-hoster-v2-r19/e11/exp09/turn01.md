```python
from itertools import product
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np

bases = list(product(range(2), repeat=2))
normals = np.array([v for v in product(range(5), repeat=4)
                    if next((a for a in v if a), 0) == 1], dtype=np.int64)
assert len(normals) == 156
u, v = np.triu_indices(780, 1)
bits = np.array([1 << i for i in range(40)], dtype=np.uint64)
full = (1 << 40) - 1
xs = (0, -1, 1)
Q = np.array([[(-1)**d * sum(x**k for k in range(d+1)) for x in xs]
              for d in range(6)], dtype=np.int64)
R = np.array([[(-x)**d for x in xs] for d in range(6)], dtype=np.int64)

def compute(slopes):
    P = np.array([(a, b, c, (s*c+t) % 5)
                  for (a,b), s in zip(bases, slopes)
                  for t in range(2) for c in range(5)], dtype=np.int64)
    # Group lines through each point by normalized affine direction.
    diff = (P[:, None, :] - P[None, :, :]) % 5
    pivot = np.take_along_axis(diff, (diff != 0).argmax(axis=2)[:, :, None], axis=2)
    normalized = (diff * np.array([0,1,3,2,4])[pivot]) % 5
    direction = normalized @ np.array([1,5,25,125])
    lines = set()
    for i, row in enumerate(direction.tolist()):
        groups = {}
        for j, key in enumerate(row):
            if key:
                groups[key] = groups.get(key, 1 << i) | (1 << j)
        lines.update(groups.values())
    assert Counter(m.bit_count() for m in lines) == {2:700, 5:8}

    # Every ambient affine plane is an intersection of two distinct hyperplanes.
    # A trace has its true rank at the first dimension in which it occurs.
    offsets = (normals @ P.T) % 5
    hypers = ((offsets[:, None, :] == np.arange(5)[None, :, None]) @ bits).ravel()
    small = {0, *map(int, bits)} | lines
    planes = set(map(int, np.unique(hypers[u] & hypers[v]))) - small
    solids = set(map(int, hypers)) - small - planes
    assert full not in small | planes | solids
    flats = [np.array(sorted(layer), dtype=np.uint64) for layer in
             ({0}, set(map(int, bits)), lines, planes, solids, {full})]

    # Back substitution on the top column of Q H* = R at x = 0,-1,1.
    H = [None]*6
    H[5] = np.ones((1,3), dtype=np.int64)
    for i in range(4,-1,-1):
        H[i] = np.tile(R[5-i], (len(flats[i]),1))
        for j in range(i+1,6):
            upper_sums = np.zeros_like(H[i])
            for start in range(0,len(flats[i]),256):
                lo = flats[i][start:start+256,None]
                rows, cols = np.nonzero((lo & flats[j]) == lo)
                np.add.at(upper_sums, start+rows, H[j][cols])
            H[i] -= upper_sums * Q[j-i]
    A, C, h1 = map(int,H[0][0])
    B, rem = divmod(h1 - 16*A - C, 4)
    assert rem == 0 and min(A,B,C) > 0
    return (A,B,C), (len(planes),len(solids)), (A,C,h1)

seeds = [(0,1,2,4), (0,0,1,1)]
results = {}
for s in seeds:
    results[s] = compute(s)
    print("seed", s, "ABC, (#planes,#hyperplanes), H*(0,-1,1):", results[s], flush=True)

for tail in product(range(5), repeat=3):
    s = (0,) + tail
    if s not in results:
        results[s] = compute(s)
assert len(results) == 125

groups = defaultdict(list)
for s, (abc, counts, evaluations) in sorted(results.items()):
    groups[abc].append(s)
print("distinct triples:", len(groups))
for (a,b,c), ss in sorted(groups.items()):
    print("ABC", (a,b,c), "multiplicity", len(ss), "representative", ss[0],
          "plane/hyperplane counts", sorted({results[s][1] for s in ss}),
          "discriminant", b*b-4*a*c)
J = {s:Fraction(4*a*c,b*b) for s,((a,b,c),_,_) in results.items()}
for name, fn in (("min",min),("max",max)):
    val = fn(J.values())
    ss = sorted(s for s in J if J[s] == val)
    print(name, "4AC/B^2", val, "representative", ss[0], "multiplicity", len(ss))
print("range of Gamma(-1):",
      (min(a-b+c for a,b,c in groups), max(a-b+c for a,b,c in groups)))
print("negative-discriminant profiles:", sorted(s for s in J if J[s] > 1))
```
