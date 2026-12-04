```python
import itertools
from collections import Counter
import numpy as np

def words(n):
    return np.array(list(itertools.product(range(3), repeat=n)), dtype=np.int16)

def weights(n):
    return 3 ** np.arange(n-1, -1, -1)

D, A, V = words(8), words(3), words(5)
w8, w3, w5 = map(weights, (8, 3, 5))
caps = np.array([8, 8, 5, 8, 8])
core = np.zeros((49, 9, 9, 9), dtype=bool)
core[0, 0, 0, 0] = True
for i, j in itertools.product(range(2), range(3)):
    shift = (int(i == 0), int(j == 0), int(j == 1))
    for _ in range(8):
        core[1:] |= np.roll(core[:-1], shift, axis=(1, 2, 3))

def feasible(x):
    t = 45 - x[:, :5].sum(axis=1)
    return (x[:, :5] <= caps).all(axis=1) & core[t, x[:, 5], x[:, 6], x[:, 7]]

neg8 = (-D % 3) @ w8
torsion = feasible(3*D)
assert not torsion[0]
hole = ~(torsion | torsion[neg8])
pivot = (D != 0).argmax(axis=1)
lines = np.flatnonzero(hole & (D[np.arange(len(D)), pivot] == 1))
by = [lines[pivot[lines] == p] for p in range(8)]
d4 = words(4)
add4 = ((d4[:, None] + d4[None, :]) % 3) @ weights(4)
def add8(a, b):
    return 81*add4[a//81, b//81] + add4[a%81, b%81]

planes = []
for p, group in enumerate(by):
    for a in group:
        for q in range(p+1, 8):
            if D[a, q]:
                continue
            bs = by[q]
            for b in bs[hole[add8(a, bs)] & hole[add8(neg8[a], bs)]]:
                span = np.array([0, a, neg8[a], b, neg8[b], add8(a,b),
                                 add8(neg8[a],b), add8(a,neg8[b]), add8(neg8[a],neg8[b])])
                for r in range(q+1, 8):
                    if D[a,r] or D[b,r]:
                        continue
                    cs = by[r]
                    planes.extend((int(a), int(b), int(c))
                                  for c in cs[hole[add8(span[:,None], cs)].all(axis=0)])
assert len(planes) == 21

neg3, neg5 = (-A % 3) @ w3, (-V % 3) @ w5
proj = [i for i in range(1, 27) if A[i, np.flatnonzero(A[i])[0]] == 1]
plus = ((V[:,None] + V[None,:]) % 3) @ w5
mul = np.stack([np.zeros(243, dtype=int), np.arange(243), neg5])

def solve(allowed):
    # Use the three most restrictive independent inputs as an evaluation basis.
    ordered = sorted(proj, key=lambda a: int(allowed[a].sum()))
    if not allowed[ordered[0]].any():
        return 0, None
    basis = []
    span = {0}
    for a in ordered:
        if a not in span:
            basis.append(a)
            B = A[basis]
            span = set(((words(len(basis)) @ B % 3) @ w3).tolist())
            if len(basis) == 3:
                break
    coordinates = np.empty((27, 3), dtype=np.int16)
    coordinates[(A @ B % 3) @ w3] = A
    h1, h2, h3 = (np.flatnonzero(allowed[a]) for a in basis)
    y0, z0 = (u.ravel() for u in np.meshgrid(h2, h3, indexing="ij"))
    checks = [a for a in ordered if a not in basis and not allowed[a].all()]
    count, example = 0, None
    for x in h1:
        y, z = y0, z0
        for a in checks:
            i,j,k = coordinates[a]
            out = plus[plus[mul[i,x], mul[j,y]], mul[k,z]]
            keep = allowed[a, out]
            y, z = y[keep], z[keep]
            if not len(y):
                break
        count += len(y)
        if len(y) and example is None:
            images = V[[x, y[0], z[0]]]
            H = coordinates[[9,3,1]] @ images % 3
            assert np.array_equal(B @ H % 3, images)
            example = H.tolist()  # row-vector convention: a @ H
    return count, example

total = 0
minima = Counter()
for P in planes:
    R = D[list(P)]
    piv = pivot[list(P)]
    free = np.array([i for i in range(8) if i not in piv])
    F = np.zeros((27, 243), dtype=bool)
    for a in range(1, 27):
        x = (A[a] @ R % 3) + 3*D
        x = x[feasible(x)]
        delta = x[:,free] - x[:,piv] @ R[:,free]
        assert not np.any(delta % 3)
        F[a, ((delta//3 % 3) @ w5)] = True
    allowed = ~(F | F[neg3][:,neg5])
    sizes = allowed[proj].sum(axis=1)
    best = proj[int(sizes.argmin())]
    minimum = int(sizes.min())
    minima[minimum] += 1
    count, H = solve(allowed)
    total += count
    print("basis", P, "tightest input", A[best].tolist(),
          "allowed outputs", minimum, "avoiding lifts", count, flush=True)
    if H is not None:
        print("first H (3 x 5):", H, flush=True)
print("minimum-domain histogram:", sorted(minima.items()))
print("total avoiding summands:", total)
```
