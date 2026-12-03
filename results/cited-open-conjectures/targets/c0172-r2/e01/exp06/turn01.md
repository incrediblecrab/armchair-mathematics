```python
from itertools import product
from collections import Counter
import numpy as np

# The prompt does not give edge lists for its named collars. Enumerate all
# simple triangulated pentagon-to-pentagon bands made by cyclic zipper steps,
# avoiding a guess about which offsets or fan widths were intended.
def states(prefix=(0,), top=0):
    if len(prefix) == 10:
        yield prefix
    else:
        for x in range(min(3, top + 1) + 1):
            yield from states(prefix + (x,), max(top, x))

S = np.array(list(states()), dtype=np.uint8)
assert S.shape == (43947, 10)
bits = np.left_shift(np.uint8(1), S)
pc = np.array([i.bit_count() for i in range(16)])
def palette(vs):
    return np.bitwise_or.reduce(bits[:, list(vs)], axis=1)

def band(k):
    j, faces = 0, []
    for i, d in enumerate(k):
        for _ in range(d):
            faces.append((i, 5+j%5, 5+(j+1)%5))
            j += 1
        faces.append((i, (i+1)%5, 5+j%5))
    assert j == 5
    return faces

shapes = [k for k in product(range(5), repeat=5)
          if sum(k) == 5 and k == min(k[t:]+k[:t] for t in range(5))]
rim = palette(range(5, 10))
center_ok = pc[rim] >= 3
proper_rim = np.all(S[:,5:] != np.roll(S[:,5:], 1, axis=1), axis=1)
guard_cap = (pc[rim] == 3) & proper_rim
summary = []
for k in shapes:
    fs = band(k)
    nb = [set() for _ in range(10)]
    for f in fs:
        for v in f:
            nb[v].update(u for u in f if u != v)
    masks = [palette(ns) for ns in nb]
    outer = np.logical_and.reduce([pc[m] >= 3 for m in masks[:5]])
    rainbow = np.logical_and.reduce([pc[palette(f)] == 3 for f in fs])
    plain_end = np.zeros(len(S), dtype=bool)
    robust_end = plain_end.copy()
    for c in range(4):
        inner = np.logical_and.reduce([pc[m | (1 << c)] >= 3 for m in masks[5:]])
        plain_end |= center_ok & inner
        robust_end |= guard_cap & ((rim & (1 << c)) == 0) & inner
    # Counts of two-ring orbits admitting a center, not counts of center choices.
    row = tuple(map(int, (outer.sum(), (outer & plain_end).sum(),
                           (outer & guard_cap).sum(),
                           (outer & rainbow & robust_end).sum())))
    summary.append(row)
    print(''.join(map(str,k)), *row)
print('columns: outer feasible; plain end; guarded end; proper core satisfying',
      'all original neighborhoods with a proper guarded-compatible center')
print('shapes', len(shapes), 'column minima', np.min(summary, axis=0).tolist(),
      'maxima', np.max(summary, axis=0).tolist(),
      'robust failures', [k for k,r in zip(shapes,summary) if not r[-1]])
```
