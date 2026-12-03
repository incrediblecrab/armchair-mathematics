```python
import shutil
import subprocess
from collections import Counter
from itertools import combinations

import numpy as np
from sympy import primerange, primitive_root

gap = shutil.which("gap")
print("GAP executable:", gap)
if gap:
    probe = 'Print("GAP ",GAPInfo.Version,"; primgrp=",LoadPackage("primgrp"),"\\n"); QUIT;\n'
    result = subprocess.run([gap, "-q", "-b"], input=probe, text=True,
                            capture_output=True, timeout=30)
    print(result.returncode, result.stdout.strip(), result.stderr.strip())

# An independently constructible catalogue subfamily: PSL(2,p) on unordered
# pairs of projective points. The base stabilizer is the split torus normalizer.
def split_pair_action(p):
    X = list(combinations(range(p + 1), 2))
    index = {x: j for j, x in enumerate(X)}
    base = index[0, p]
    s = pow(int(primitive_root(p)), 2, p)
    H = [[s*x % p for x in range(p)] + [p],
         [p] + [(-pow(x, -1, p)) % p for x in range(1, p)] + [0]]

    def image(y, perm):
        a, b = X[y]
        a, b = perm[a], perm[b]
        return index[(a,b) if a < b else (b,a)]

    color = np.full(len(X), -1, dtype=np.int32)
    orbits = []
    for seed in [base, *range(len(X))]:
        if color[seed] >= 0:
            continue
        orb = [seed]
        color[seed] = len(orbits)
        for y in orb:
            for g in H:
                z = image(y, g)
                if color[z] < 0:
                    color[z] = len(orbits)
                    orb.append(z)
        orbits.append(orb)
    r = len(orbits)
    Q = np.zeros((r, r, r), dtype=np.int32)
    for h, orb in enumerate(orbits):
        a, b = X[orb[0]]
        bx, bz = (1, 0) if b == p else (b, 1)
        scale = pow((bx-a*bz) % p, -1, p)
        A, C = bx*scale % p, bz*scale % p
        assert (A-a*C) % p == 1
        g = []
        for x in range(p):
            den = (C*x+1) % p
            g.append((A*x+a)*pow(den, -1, p) % p if den else p)
        g.append(b)
        translate = np.array([image(y, g) for y in range(len(X))])
        assert translate[base] == orb[0]
        counts = np.bincount(color*r + color[translate], minlength=r*r)
        Q[:, h, :] = counts.reshape(r, r)
    return X, orbits, Q

def shells(M):
    r = len(M)
    seen = np.zeros(r, dtype=bool)
    front = seen.copy()
    front[0] = True
    layers = []
    while front.any():
        layers.append(np.flatnonzero(front))
        seen |= front
        front = M[front].any(axis=0) & ~seen
    assert seen.all(), "unexpected disconnected nonempty union"
    return layers

def intersection_array(M, layers):
    bs, cs = [], []
    for i, layer in enumerate(layers):
        for j, result in ((i-1, cs), (i+1, bs)):
            if 0 <= j < len(layers):
                counts = M[np.ix_(layer, layers[j])].sum(axis=1)
                if np.any(counts != counts[0]):
                    return None
                result.append(int(counts[0]))
    return tuple(bs), tuple(cs)

def screen(p):
    X, orbits, Q = split_pair_action(p)
    r = len(orbits)
    sizes = np.array([len(o) for o in orbits])
    transpose = []
    for j in range(r):
        inverse, = np.flatnonzero(Q[j, :, 0])
        transpose.append(int(inverse))
    assert all(transpose[t] == j for j, t in enumerate(transpose))
    live = []
    single_diam = Counter()
    realized = []
    for j in range(1, r):
        t = transpose[j]
        if t < j:
            continue
        M = Q[j] if j == t else Q[j] + Q[t]
        assert np.array_equal(sizes[:, None]*M, (sizes[:, None]*M).T)
        layers = shells(M)
        d = len(layers)-1
        single_diam[d] += 1
        reps = tuple(X[orbits[z][0]] for z in sorted({j,t}))
        if d >= 5:
            live.append((reps, M))
            arr = intersection_array(M, layers)
            if arr:
                realized.append(((reps,), arr))
    checked = surviving = 0
    def extend(start, prev, names):
        nonlocal checked, surviving
        for z in range(start, len(live)):
            reps, add = live[z]
            M = prev + add
            layers = shells(M)
            checked += 1
            if len(layers) <= 5:
                continue
            surviving += 1
            new = names + (reps,)
            arr = intersection_array(M, layers)
            if arr:
                realized.append((new, arr))
            extend(z+1, M, new)
    for z, (reps, M) in enumerate(live):
        extend(z+1, M, (reps,))
    print("p,degree,rank,single_diam_hist,multi_checked,multi_d>=5,DR:",
          p, len(X), r, dict(sorted(single_diam.items())), checked, surviving,
          realized, flush=True)

for p in primerange(23, 90):
    if 257 <= p*(p+1)//2 <= 4095:
        screen(int(p))
```
