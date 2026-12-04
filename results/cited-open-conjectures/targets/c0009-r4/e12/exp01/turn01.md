```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# First filter: project each anchored neighborhood onto two of its three levels.
# All red-path tests use the original linear cut, never a cyclic red embedding.
N = 40
profiles = {
    d: [s for s in product(range(6, 10), repeat=3) if sum(s) == d]
    for d in (24, 25)
}
pairs = sorted({(s[i], s[j]) for ps in profiles.values() for s in ps
                for i, j in combinations(range(3), 2)})
tables = {}
for m, n in pairs:
    h = m + n
    inds = np.array(list(combinations(range(h), n)), dtype=np.int16)
    w = np.zeros((len(inds), h), dtype=np.int8)
    w[np.arange(len(w))[:, None], inds] = 1
    # A nonincreasing subsequence is a red clique, independent of the cut.
    w = w[(m + np.cumsum(2*w - 1, axis=1).max(axis=1)) <= 9]
    T = np.zeros((3, 17, 17, 17, 17), dtype=bool)
    total = 0
    for c in range(h + 1):
        # Cyclic order is z,w[0],...,w[h-1]; linear order is w[c:],z,w[:c].
        pos = np.r_[np.arange(c, h), np.arange(c)]
        x = w[:, pos]
        row = np.zeros_like(x)
        col = np.zeros_like(x)
        good = np.ones(len(x), dtype=bool)
        for span in range(1, h):
            red = np.where(pos[:-span] < pos[span:],
                           x[:, :-span] >= x[:, span:],
                           x[:, span:] >= x[:, :-span])
            # Longest alternating path in edges starting at the left/right
            # extreme, with the current pair as its first edge.
            left = (1 + col[:, span:]) * red
            right = (1 + row[:, :-span]) * red
            good &= ~((left >= 9) | (right >= 9)).any(axis=1)
            np.maximum(row[:, :-span], left, out=row[:, :-span])
            np.maximum(col[:, span:], right, out=col[:, span:])
        v = w[good]
        total += len(v)
        if not len(v):
            continue
        # The two marked anchors u,v must occupy levels 0,1 in cyclic order.
        # Store exact counts of unmarked level vertices in the four LINEAR gaps
        # of the three marked points z,u,v.
        marks = (v == 0).astype(np.int32).T @ (v == 1).astype(np.int32)
        for p, q in zip(*np.nonzero(np.triu(marks, 1))):
            if q < c:       # z,u,v
                key = (0, h-c, p, q-p-1, c-q-1)
            elif p < c:     # v,z,u
                key = (1, q-c, h-q-1, p, c-p-1)
            else:           # u,v,z
                key = (2, p-c, q-p-1, h-q-1, c)
            T[key] = True
    for axis in range(1, 5):
        np.logical_or.accumulate(T, axis=axis, out=T)
    tables[m, n] = T
    print("level sizes", (m, n), "valid word-cut pairs", total, flush=True)

A = np.array([a for a in combinations(range(N), 4)
              if a <= tuple(39-i for i in reversed(a))], dtype=np.int16)
G = np.column_stack((A[:, 0], np.diff(A, axis=1)-1, 39-A[:, 3]))
cycgaps = np.column_stack((G[:, 1:4], G[:, 0]+G[:, 4]))
possible = {}
for z in range(4):
    order = [(z+i) % 4 for i in (1, 2, 3)]
    data = {}
    for i, j in combinations(range(3), 2):
        u, v = order[i], order[j]
        omit = 6-z-u-v
        # Removing the fourth anchor merges two gaps but does NOT free its seat.
        cap = np.delete(G, omit+1, axis=1)
        cap[:, omit] += G[:, omit+1]
        case = 0 if z < u < v else (1 if v < z < u else 2)
        data[i, j] = (case, *np.minimum(cap, 16).T)
    for d in profiles:
        possible[z, d] = np.logical_or.reduce([
            np.logical_and.reduce([tables[s[i], s[j]][key]
                                   for (i, j), key in data.items()])
            for s in profiles[d]
        ])

basic_any = np.zeros(len(A), dtype=bool)
joint_any = np.zeros(len(A), dtype=bool)
for hi in combinations(range(4), 2):
    d = [25 if i in hi else 24 for i in range(4)]
    # Every outsider in a cyclic gap misses at least one flank; anchor i
    # has at most 39-d[i] missed outsiders. This includes the split wrap gap.
    caps = [78-d[i]-d[(i+1) % 4] for i in range(4)]
    basic = (cycgaps <= caps).all(axis=1)
    joint = basic & np.logical_and.reduce([possible[i, d[i]] for i in range(4)])
    basic_any |= basic
    joint_any |= joint
    print("degree-25 pair", hi, "gap bound / plus projections",
          int(basic.sum()), int(joint.sum()))
print("linear placements up to reflection:", len(A))
print("union over degree assignments: gap bound", int(basic_any.sum()),
      "plus projections", int(joint_any.sum()))
print("new exclusions by largest cyclic gap:",
      sorted(Counter(map(int, cycgaps[basic_any & ~joint_any].max(axis=1))).items()))
print("first new exclusions:", A[basic_any & ~joint_any][:12].tolist())
print("Survivors are anchor projections, not completed colorings.")
```
