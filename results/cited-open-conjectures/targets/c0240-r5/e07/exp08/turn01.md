```python
import numpy as np
from itertools import product

pop8 = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)

def pop(a):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(a)
    return pop8[np.ascontiguousarray(a).view(np.uint8).reshape(-1, 8)].sum(
        axis=1, dtype=np.uint8
    )

def omit_or_keep(keys, weights, clear):
    k = np.concatenate((keys, keys & clear))
    w = np.concatenate((weights, weights))
    order = np.argsort(k, kind="stable")
    k, w = k[order], w[order]
    starts = np.r_[0, np.flatnonzero(k[1:] != k[:-1]) + 1]
    return k[starts], np.add.reduceat(w, starts)

def experiment(m, h, B):
    n = m * h
    full = (1 << n) - 1
    star = 1 << (n - len(B))
    shifts = [
        {( (a+x) % m, (b+y) % h) for a, b in B}
        for y in range(h) for x in range(m)
    ]
    assert len({frozenset(t) for t in shifts}) == n

    # Every self-compatible orbit has two witnesses differing by (0,1).
    # Pin one such ordered pair; undo this conditioning by exact double counting.
    pinned = shifts[0] | shifts[m]
    keys = np.array([full], dtype=np.uint64)
    weights = np.array([1], dtype=np.int64)
    for x in range(m):
        for y in range(h):
            if (x, y) in pinned:
                continue
            killed = sum(1 << i for i, t in enumerate(shifts) if (x, y) in t)
            if len(keys) > 2_500_000:
                print("memory guard before fibre/phase", x, y, "states", len(keys), flush=True)
                return
            keys, weights = omit_or_keep(keys, weights, np.uint64(full ^ killed))
    assert int(weights.sum()) == 1 << (n - len(pinned))

    def rot(a, d):
        s = m*d
        return ((a << np.uint64(s)) & np.uint64(full)) | (a >> np.uint64(n-s))

    once = rot(keys, 1)
    pairs = pop(keys & once)
    assert np.all(pairs > 0)
    eligible = np.ones(len(keys), dtype=bool)
    for d in range(2, h//2 + 1):
        eligible &= (keys & rot(keys, d)) != 0

    # Count by witness count, number of possible ordered anchors, and
    # vertical orbit length. h is prime in both experiments.
    r = pop(keys[eligible]).astype(np.intp)
    a = pairs[eligible].astype(np.intp)
    moving = (keys[eligible] != once[eligible]).astype(np.intp)
    sh = (n+1, n+1, 2)
    signatures = np.zeros(sh, dtype=np.int64)
    mass = np.zeros(sh, dtype=np.int64)
    np.add.at(signatures, (r, a, moving), 1)
    np.add.at(mass, (r, a, moving), weights[eligible])
    H = [0]*(n+1)
    orbits = [0]*(n+1)
    for i, j, v in zip(*np.nonzero(signatures)):
        i, j, v = int(i), int(j), int(v)
        z, rem = divmod(n*int(mass[i,j,v]), j)
        assert rem == 0
        H[i] += z
        z, rem = divmod(n*int(signatures[i,j,v]), j*(h if v else 1))
        assert rem == 0
        orbits[i] += z

    # Feasible orbit list: every signature with a strict majority of
    # phases at horizontal witness coordinate 0.
    rows = sorted({x for x, _ in B})
    good = 0
    for local in product(range(1 << h), repeat=len(rows)):
        row = dict(zip(rows, local))
        phases = sum(all((row[x] >> ((y+d) % h)) & 1 for x,y in B) for d in range(h))
        good += (2*phases > h)
    lower = good << (n - h*len(rows))

    # For a minimum signature of size i every member intersects it.
    # By translation symmetry each witness belongs to the same exact
    # number of self-compatible sets having >=i witnesses.
    bounds = {}
    for i in range(1, n+1):
        if not H[i]:
            continue
        incidence = sum(j*H[j] for j in range(i,n+1))
        assert incidence % n == 0
        bounds[i] = min(sum(H[i:]), i*(incidence//n))
    print("n", n, "anchored signatures", len(keys), "self-compatible vertical orbits",
          sum(orbits), "eligible set count", sum(H), flush=True)
    print("histogram (witnesses, orbit count, set count)",
          [(i,orbits[i],H[i]) for i in range(n+1) if H[i]], flush=True)
    print("majority lower", lower, "star", star, "upper", max(bounds.values()),
          "minimum witness counts still allowing strict excess",
          [(i,b) for i,b in bounds.items() if b > star], flush=True)

for m,h,B in [
    (7,5,{(0,0),(0,1),(1,0),(1,2)}),
    (13,3,{(0,0),(0,1),(1,0),(3,1),(9,2)}),
]:
    print("starting", m*h, flush=True)
    experiment(m,h,B)
```
