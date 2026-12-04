```python
import itertools as it
import tempfile
from pathlib import Path
import numpy as np

work = Path(tempfile.mkdtemp(prefix="ktt_rank8_"))
print("work", work, flush=True)

# Horn inequalities in rank n: sum_I lambda + sum_J mu >= sum_K nu.
# tau(I) is the Grassmannian partition of a zero-based subset I.
horn = {1: []}
for n in range(2, 9):
    horn[n] = []
    for r in range(1, n):
        subs = list(it.combinations(range(n), r))
        tau = np.array([tuple(i-j for j, i in reversed(list(enumerate(s))))
                        for s in subs], dtype=np.int16)
        size = tau.sum(axis=1)
        a, b, c = np.where(size[:, None, None] + size[None, :, None]
                           == size[None, None, :])
        for I, J, K in horn[r]:
            u = tau[:, list(I)].sum(axis=1)
            v = tau[:, list(J)].sum(axis=1)
            w = tau[:, list(K)].sum(axis=1)
            ok = u[a] + v[b] >= w[c]
            a, b, c = a[ok], b[ok], c[ok]
        horn[n].extend((subs[i], subs[j], subs[k]) for i, j, k in zip(a, b, c))
print("Horn triples by rank", [len(horn[n]) for n in range(1, 9)], flush=True)

alpha = (2, 4, 6)
B = [(2, 5), (3, 5), (3, 6)]  # positions of the two drops
def normals(P, Q):
    heights = np.array(alpha + P + Q, dtype=np.int16)
    raw = set()
    for I, J, K in horn[8]:
        R = tuple(7-i for i in K)
        v = [sum(i < h for i in S) for S, hs in ((I, alpha), (J, P), (R, Q))
             for h in hs]
        row = 8*np.array(v, dtype=np.int16) - len(I)*heights
        g = int(np.gcd.reduce(abs(row)))
        assert g
        raw.add(tuple(map(int, row//g)))
    # On the nonnegative orthant, a componentwise larger row is redundant
    # for weak feasibility and also for the all-strict test.
    keep = []
    for row in sorted(raw, key=lambda x: (sum(x), x)):
        if not any(all(a <= b for a, b in zip(prev, row)) for prev in keep):
            keep.append(row)
    return heights, np.array(keep, dtype=np.int16)

shape = (8,)*7
grid = np.indices(shape, dtype=np.int16).reshape(7, -1).T.copy()
def mask(heights, rows, shift):
    # shift=0: weak feasibility on [0,7]^7; shift=1: strict on [1,8]^7.
    ix = np.flatnonzero(((grid @ heights + shift*int(heights.sum())) % 8) == 0)
    x = grid[ix] + shift
    for chunk in np.array_split(rows, (len(rows)+15)//16):
        good = np.all(x @ chunk.T >= shift, axis=1)
        ix, x = ix[good], x[good]
    out = np.zeros(shape, dtype=bool)
    out.ravel()[ix] = True
    return out

def slices(g):
    return (tuple(slice(int(a), 8) for a in g),
            tuple(slice(0, 8-int(a)) for a in g))

# Interchanging beta and gamma, and simultaneously dualizing all three
# flags, reduce the nine ordered block choices to these four.
for p, q in [(0, 0), (0, 1), (0, 2), (1, 1)]:
    heights, rows = normals(B[p], B[q])
    weak = mask(heights, rows, 0)
    strict = mask(heights, rows, 1)
    ids = np.flatnonzero(weak.ravel())
    ids = ids[np.argsort(grid[ids].sum(axis=1), kind="stable")]
    todo = weak.copy()
    todo.flat[0] = False
    minimal = strict.copy()
    generators = []
    for i in ids:
        if not todo.flat[i]:
            continue
        g = grid[i]
        dst, src = slices(g)
        todo[dst] &= ~weak[src]
        minimal[dst] &= ~strict[src]
        generators.append(g.copy())
    assert not todo.any()
    m = grid[minimal.ravel()] + 1
    x = grid[strict.ravel()] + 1
    spreads = np.column_stack((x[:, :3].sum(1), x[:, 3:5].sum(1), x[:, 5:].sum(1)))
    survive = (spreads.min(1) >= 3) & (spreads.max(1) >= 6)
    np.savez_compressed(work / f"case{p}{q}.npz", heights=heights, rows=rows,
                        generators=np.array(generators), minimal=m)
    print("case", p, q, "Horn rows", len(rows), "weak incl zero", len(ids),
          "weak indecomposables", len(generators), "strict", len(x),
          "strict beyond spread exclusions", int(survive.sum()),
          "minimal strict", len(m), "first five", m[:5].tolist(), flush=True)
`` authentication
