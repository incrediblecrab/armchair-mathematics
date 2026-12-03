```python
from functools import cache
from itertools import combinations, product
from random import Random

@cache
def deletions(n, k):
    full = (1 << n) - 1
    return tuple(full ^ sum(1 << v for v in S)
                 for z in range(k) for S in combinations(range(n), z))

def reaches(rows, u, live, target):
    seen = todo = 1 << u
    while todo and seen & target != target:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length() - 1] & live & ~seen
        todo |= new
        seen |= new
    return seen & target == target

def audit(rows, k, probes):
    n = len(rows)
    rev = [sum(1 << u for u in range(n) if rows[u] >> v & 1)
           for v in range(n)]
    lives = deletions(n, k)
    for live in lives:
        u = (live & -live).bit_length() - 1
        if not (reaches(rows, u, live, live) and reaches(rev, u, live, live)):
            return None
    critical = 0
    for u, v in probes:
        vb = 1 << v
        both = (1 << u) | vb
        assert rows[u] & vb
        rows[u] ^= vb
        critical += any(not reaches(rows, u, live, vb)
                        for live in lives if live & both == both)
        rows[u] |= vb
    return critical

def side(k, m, endpoint, is_y):
    masks = range(1 << m)
    offdiag = range(0, 1 << m, 2)
    shallow = tuple(k - (endpoint == i) for i in range(2))
    deep = (k - 1, k)
    want = (deep, shallow) if is_y else (shallow, deep)
    result = []
    for p in product(offdiag, masks, masks, offdiag):
        a, b, c, d = (v.bit_count() for v in p)
        if ((a + b, c + d), (a + c, b + d)) != want:
            continue
        base = 2 * m if is_y else 0
        result.append(tuple(sum(1 << (base + j*m + (t+s) % m)
                                for j in range(2) for s in range(m)
                                if p[2*i+j] >> s & 1)
                            for i in range(2) for t in range(m)))
    return result

rng = Random(20261202)
for k, m in ((3, 3), (3, 4), (4, 4)):
    n = 4*m
    control = [(u, (u+j) % n) for u in range(n) for j in range(1, k+1)]
    rows = [sum(1 << v for a, v in control if a == u) for u in range(n)]
    assert all(r.bit_count() == k for r in rows)
    assert all(sum(r >> v & 1 for r in rows) == k for v in range(n))
    assert audit(rows, k, control) == len(control)
    print("control", (k, m), "strong; critical arcs =", len(control),
          "; (k,k) vertices =", n, flush=True)

    X = [side(k, m, f, False) for f in range(2)]
    Y = [side(k, m, g, True) for g in range(2)]
    probes = [(2*m, 0), (2*m, m), (3*m, 0)]
    hist = [0]*5  # failed connectivity, then 0,1,2,3 critical heavy representatives
    for f, g, s in product(range(2), range(2), range(m)):
        cross = [0]*n
        for t in range(m):
            for u, v in probes:
                cross[u+t] |= 1 << (v+t)
            cross[f*m+t] |= 1 << ((2+g)*m + (t+s) % m)
        pool = range(len(X[f]) * len(Y[g]))
        chosen = pool if m == 3 else rng.sample(pool, 32)
        for idx in chosen:
            i, j = divmod(idx, len(Y[g]))
            rows = [a | b for a, b in zip(X[f][i] + Y[g][j], cross)]
            score = audit(rows, k, probes)
            hist[0 if score is None else 1 + score] += 1
    print("direct lift audit", (k, m), "exhaustive" if m == 3 else "stratified sample",
          "[not strong, strong with 0,1,2,3] =", hist, flush=True)
```
