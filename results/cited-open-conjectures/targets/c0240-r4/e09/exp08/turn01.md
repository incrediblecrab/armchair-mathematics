```python
import numpy as np
from collections import Counter

# Bit i+7*j represents (i,j). In a packed key the low seven bits are
# the labels; the upper layers are the two XOR offsets. The map is involutive.
def key(w):
    a = w & 127
    return w ^ (a << 7) ^ (a << 14)

def submasks(m):
    out = [m]
    while out[-1]:
        out.append((out[-1] - 1) & m)
    return np.array(out[::-1], dtype=np.int32)

points = [(i, j) for i in (2, 4) for j in range(3)] + [(5, 0), (5, 1), (6, 0)]
shifts = {(s, t): sum(1 << ((i+s) % 7 + 7*((j+t) % 3)) for i, j in points)
          for s in range(7) for t in range(3)}
B = shifts[0, 0]
ALL = (1 << 21) - 1
assert B.bit_count() == 9 and len(set(shifts.values())) == 21

# good[p,a] iff offset difference p and label difference a give
# agreement on at least one entire translate.
good = np.zeros(1 << 21, dtype=bool)
for b in shifts.values():
    good[key(submasks(ALL ^ b))] = True
raw = key(np.arange(1 << 21, dtype=np.int32))
direct = np.zeros_like(good)
for b in shifts.values():
    direct |= (raw & b) == 0
assert np.array_equal(direct, good)
table = good.reshape(-1, 128)
print("B mask:", B, "good differences:", int(good.sum()),
      "histogram {allowed label differences: number of offsets}:",
      dict(sorted(Counter(map(int, table.sum(axis=1))).items())))

# Principal words vanish on B (equivalently, take their complements as sets).
principal = key(submasks(ALL ^ B))
restrictions = submasks(B)
lookup = key(restrictions)[:, None] ^ principal
assert lookup.shape == (512, 4096)
labels = np.arange(128, dtype=np.int32)
templates = [("ball", -1, np.array([0] + [1 << i for i in range(7)], dtype=np.int32))]
for s in range(7):
    fixed = sum(1 << ((i+s) % 7) for i in (2, 4, 5, 6))
    templates.append(("cube", s, submasks(127 ^ fixed)))

multi = Counter()
for name, s, L in templates:
    assert len(L) == 8 and table[0, L[:, None] ^ L].all()
    # common[k] checks all eight differences, NOT just the packet center.
    common = table.copy()
    for a in L[1:]:
        common &= table[:, labels ^ a]
    common = common.ravel()

    # Translating a packet center by a principal word permutes its principal
    # neighbors, so 512 restriction representatives cover every center.
    kept = common[lookup].sum(axis=1)
    overlap = (restrictions[:, None] == (key(L) & B)).sum(axis=1)
    disjoint = overlap == 0
    loss = 4096 - kept
    best = int(loss[disjoint].min())
    print(name, s, "disjoint center classes:", int(disjoint.sum()),
          "minimum principal words lost:", best,
          "best one-packet total:", 4096 - best + 8,
          "first attaining B-restriction:", int(restrictions[disjoint & (loss == best)][0]))

    if name != "cube":
        continue
    free = int(L[-1])
    for t in range(3):
        if (s, t) == (0, 0):
            continue
        b = shifts[s, t]
        # Each shifted principal family supplies 512 mutually compatible,
        # disjoint packets. Trade only packets completely outside principal.
        bases = np.unique(key(submasks(ALL ^ b)) & ~free)
        assert len(bases) == 512
        bases = bases[~np.isin(key(bases) & B, key(L) & B)]
        compatible = common[bases[:, None] ^ principal]
        # Cheapest first, breaking ties by packed base. Cumulative AND charges
        # the union of incompatible principal neighbors exactly once.
        order = np.argsort(-compatible.sum(axis=1), kind="stable")
        survivors = np.logical_and.accumulate(compatible[order], axis=0).sum(axis=1)
        totals = survivors + 8*np.arange(1, len(bases)+1)
        row = (len(bases), int(totals.max()), int(totals.argmax()+1),
               int(4096-survivors[-1]), int(totals[-1]))
        multi[row] += 1
print("multi-packet trades {(disjoint packets, best nonempty prefix total,"
      " packets at best, union loss at end, final word count): number of shifts}")
for row, count in sorted(multi.items()):
    print(row, count)
```
