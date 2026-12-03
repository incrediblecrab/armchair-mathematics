```python
import itertools
import math
import tempfile
from collections import Counter
import numpy as np

# Every spanning ten-column multiset admits the affine frame 0,e1,...,e5.
V = 243
I = np.arange(V, dtype=np.uint8)
powers = 3 ** np.arange(5)
coord = (np.arange(V)[:, None] // powers) % 3
bary = np.column_stack(((1 - coord.sum(axis=1)) % 3, coord))
frame = (0, 1, 3, 9, 27, 81)

def encode(b):
    return ((b[:, 1:] % 3) @ powers).astype(np.uint8)

frame_aut = np.array([encode(bary[:, p]) for p in itertools.permutations(range(6))])
exchange = {}
for i in range(6):
    for x in range(V):
        if bary[x, i]:
            t = (bary[:, i] * bary[x, i]) % 3
            b = bary - t[:, None] * bary[x]
            b[:, i] = t
            exchange[i, x] = encode(b)

# An edge records the canonical child after adding one point to a parent.
# For future extensions also retain an affine map into the child's chart.
edges = []
maps = []
reps = [frame]
autos = [frame_aut]
for n in range(7, 11):
    edge = np.full((len(reps), V), -1, dtype=np.int32)
    morph = np.empty((len(reps), V, V), np.uint8) if n < 10 else None
    children, child_aut, orders = [], [], []
    mass = 0
    for pi, parent in enumerate(reps):
        for x in range(V):
            if edge[pi, x] >= 0:
                continue
            child = parent + (x,)
            ci = len(children)
            children.append(child)
            generators = []
            order = 0
            # Mark every way to reach this child by deleting a point,
            # normalizing its parent, then applying a parent automorphism.
            for j, y in enumerate(child):
                if y in child[:j]:
                    continue
                extra = list(child[6:])
                if j < 6:
                    pos = next((h for h, z in enumerate(extra) if bary[z, j]), None)
                    if pos is None:
                        continue
                    f = exchange[j, extra.pop(pos)]
                else:
                    extra.pop(j - 6)
                    f = I
                a = 0
                for h, z in enumerate(extra):
                    v = int(f[z])
                    f = maps[h][a, v][f]
                    a = int(edges[h][a, v])
                A = autos[a]
                ys = A[:, f[y]]
                vs, ix = np.unique(ys, return_index=True)
                old = edge[a, vs]
                assert np.all((old == -1) | (old == ci))
                edge[a, vs] = ci
                if morph is not None:
                    morph[a, vs] = np.argsort(A[ix][:, f], axis=1)
                if a == pi:
                    keep = ys == x
                    order += int(keep.sum())
                    if n < 10 and keep.any():
                        generators.append(A[keep][:, f])
            assert order and edge[pi, x] == ci
            orders.append(order)
            if n < 10:
                child_aut.append(np.concatenate(generators))
            stabilizer = order * math.prod(math.factorial(k) for k in Counter(child).values())
            w, rem = divmod(math.factorial(n), stabilizer)
            assert rem == 0
            mass += w
    # Independent labeled-orbit count: Gaussian binomial [n-1 choose 5]_3.
    expected = math.prod(3**(n-1) - 3**j for j in range(5)) // math.prod(V - 3**j for j in range(5))
    assert mass == expected and np.all(edge >= 0)
    print("columns", n, "spanning classes", len(children), "labeled kernel mass", mass, flush=True)
    edges.append(edge)
    maps.append(morph)
    reps, autos = children, child_aut

# Indexed cardinality DP: dp[t,z] counts choices of precisely t packet labels.
pred = (((coord[None, :, :] - coord[:, None, :]) % 3) @ powers).astype(np.intp)
base = np.zeros((11, V), dtype=np.uint32)
base[0, 0] = 1
for x in frame:
    for _ in range(2):
        base[1:] += base[:-1][:, pred[x]]
X = np.array(reps, np.uint8)
layers = []
for start in range(0, len(X), 64):
    batch = X[start:start+64]
    dp = np.repeat(base[None], len(batch), axis=0)
    for xs in batch[:, 6:].T:
        idx = pred[xs][:, None, :]
        for _ in range(2):
            dp[:, 1:] += np.take_along_axis(dp[:, :-1], idx, axis=2)
    layers.append(dp[:, 10].copy())
N = np.concatenate(layers)
assert np.all(N.sum(axis=1) == math.comb(20, 10))
sizes = np.count_nonzero(N, axis=1)
print("ten-label sumset size -> number of classes:", sorted(Counter(map(int, sizes)).items()))
print("full classes:", int((sizes == V).sum()), "of", len(X))
if np.any(sizes == V):
    print("smallest indexed target count across full classes:", int(N[sizes == V].min()))
for i in np.flatnonzero(sizes != V)[:12]:
    print("screen miss: frame +", X[i, 6:].tolist(), "size", sizes[i],
          "first absent targets", np.flatnonzero(N[i] == 0)[:10].tolist())
with tempfile.NamedTemporaryFile(prefix="egz-packet-classes-", suffix=".npz", dir=".", delete=False) as out:
    np.savez_compressed(out, columns=X, sizes=sizes, orders=np.array(orders))
    print("computed class data:", out.name)
```
