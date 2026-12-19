```python
import itertools
import math
from collections import Counter
import numpy as np

# If all heavy points span a hyperplane H, try nine doubled points spanning H
# and two single packets outside H. Regenerate the nine-column classes in H
# independently of the ten-column file.
V = 81
powers = 3 ** np.arange(4)
coord = (np.arange(V)[:, None] // powers) % 3
bary = np.column_stack(((1 - coord.sum(axis=1)) % 3, coord))
frame = (0, 1, 3, 9, 27)
ident = np.arange(V, dtype=np.uint8)

def encode(b):
    return ((b[:, 1:] % 3) @ powers).astype(np.uint8)

perms = np.array([encode(bary[:, p]) for p in itertools.permutations(range(5))])
exchange = {}
for i in range(5):
    for x in range(V):
        if bary[x, i]:
            t = (bary[:, i] * bary[x, i]) % 3
            b = bary - t[:, None] * bary[x]
            b[:, i] = t
            exchange[i, x] = encode(b)

edges, maps = [], []
reps, autos = [frame], [perms]
for n in range(6, 10):
    edge = np.full((len(reps), V), -1, np.int32)
    morph = np.empty((len(reps), V, V), np.uint8) if n < 9 else None
    children, next_aut = [], []
    mass = 0
    for pi, parent in enumerate(reps):
        for x in range(V):
            if edge[pi, x] >= 0:
                continue
            child = parent + (x,)
            ci = len(children)
            children.append(child)
            generators, order = [], 0
            for j, y in enumerate(child):
                if y in child[:j]:
                    continue
                extra = list(child[5:])
                if j < 5:
                    pos = next((h for h, z in enumerate(extra) if bary[z, j]), None)
                    if pos is None:
                        continue
                    f = exchange[j, extra.pop(pos)]
                else:
                    extra.pop(j-5)
                    f = ident
                a = 0
                for h, z in enumerate(extra):
                    v = int(f[z])
                    f = maps[h][a, v][f]
                    a = int(edges[h][a, v])
                A = autos[a]
                ys = A[:, f[y]]
                vs, ix = np.unique(ys, return_index=True)
                assert np.all((edge[a, vs] == -1) | (edge[a, vs] == ci))
                edge[a, vs] = ci
                if morph is not None:
                    morph[a, vs] = np.argsort(A[ix][:, f], axis=1)
                if a == pi:
                    keep = ys == x
                    order += int(keep.sum())
                    if n < 9 and keep.any():
                        generators.append(A[keep][:, f])
            assert order and edge[pi, x] == ci
            if n < 9:
                next_aut.append(np.concatenate(generators))
            stabilizer = order * math.prod(math.factorial(m) for m in Counter(child).values())
            w, rem = divmod(math.factorial(n), stabilizer)
            assert rem == 0
            mass += w
    expected = math.prod(3**(n-1) - 3**j for j in range(4)) // math.prod(V - 3**j for j in range(4))
    assert mass == expected and np.all(edge >= 0)
    edges.append(edge)
    maps.append(morph)
    reps, autos = children, next_aut
    print("hyperplane columns, classes, labeled kernel mass:", n, len(reps), mass, flush=True)

pred = (((coord[None, :, :] - coord[:, None, :]) % 3) @ powers).astype(np.intp)
full = trials = 0
layer_min = np.full(3, 10**6, dtype=np.int64)
min_target = math.comb(20, 10)
for cols in reps:
    dp = np.zeros((11, V), dtype=np.int32)
    dp[0, 0] = 1
    for x in cols:
        for _ in range(2):
            dp[1:] += dp[:-1][:, pred[x]]
    assert all(int(dp[t].sum()) == math.comb(18, t) for t in (8, 9, 10))
    layer_min = np.minimum(layer_min, dp[8:11].min(axis=1))
    # A linear change fixing H puts the first outsider at (0,1).
    # The second is (h,a); test every h in H and both nonzero a.
    for a in (1, 2):
        N = np.zeros((V, 3, V), dtype=np.int32)
        N[:, 0, :] = dp[10]
        N[:, 1, :] += dp[9]
        N[:, a, :] += dp[9][pred]
        N[:, (1+a) % 3, :] += dp[8][pred]
        assert np.all(N.sum(axis=(1, 2)) == math.comb(20, 10))
        full += int(np.all(N > 0, axis=(1, 2)).sum())
        trials += V
        min_target = min(min_target, int(N.min()))
print("minimum indexed counts in H for 8,9,10 of 18:", layer_min.tolist())
print("nine doubles plus two outsiders: full, tested, minimum indexed target count:",
      full, trials, min_target)

# Exercise the other branches on explicit full-support sequences. Every point
# has multiplicity 7 (first ten) or 5 (last three), so an allocation of twenty
# packets omits exactly three of the available twenty-three.
e, f, g, h, j = np.eye(5, dtype=int)
common = [0*e, e, -e, f, -f, g, -g]
cases = {
    "heavy rank 4, one usable outsider": common + [h, -h, e+f, e+g, f+g, j],
    "heavy rank 3, three usable outsiders": common + [e+f, e+g, f+g, h, j, h+j],
}
p5 = 3 ** np.arange(5)
v5 = (np.arange(243)[:, None] // p5) % 3
pred5 = (((v5[None, :, :] - v5[:, None, :]) % 3) @ p5).astype(np.intp)
caps = np.array([2]*10 + [1]*3)
mult = [7]*10 + [5]*3
for name, cols in cases.items():
    X = np.array(cols)
    labels = (X % 3) @ p5
    hist = Counter()
    for omitted in itertools.combinations_with_replacement(range(13), 3):
        reserved = caps - np.bincount(omitted, minlength=13)
        if reserved.min() < 0:
            continue
        dp = np.zeros((11, 243), dtype=np.int32)
        dp[0, 0] = 1
        for x in np.repeat(labels, reserved):
            dp[1:] += dp[:-1][:, pred5[x]]
        assert dp[10].sum() == math.comb(20, 10)
        hist[int(np.count_nonzero(dp[10]))] += 1
    witness = [3] + [7]*6 + [0]*6
    assert sum(witness) == 45 and not np.any((witness @ X) % 9)
    indexed = math.prod(math.comb(m, c) for m, c in zip(mult, witness))
    print(name, "sumset size -> allocation count:", sorted(hist.items()),
          "; 45-term witness contributes", indexed)
```
