```python
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np

p = 19
n = p*p
inv = [0] + [pow(i, -1, p) for i in range(1, p)]
xy = [(v % p, v // p) for v in range(n)]
bit = [1 << i for i in range(n+p+1)]
E = (0, 0, 1)

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def direction(P, Q):
    x, y, z = ((a-b) % p for a, b in zip(P, Q))
    if z:
        return (x*inv[z] % p) + p*(y*inv[z] % p)
    if y:
        return n + x*inv[y] % p
    assert x
    return n+p

def certify(S, mask):
    S = sorted(S)
    assert len(S) == len(set(S)) == 19
    directions = set()
    for P, Q in combinations(S, 2):
        v = tuple((b-a) % p for a, b in zip(P, Q))
        u = inv[next(t for t in reversed(v) if t)]
        directions.add(tuple(t*u % p for t in v))
    decoded = {(i % p, i//p, 1) if i < n else
               (i-n, 1, 0) if i < n+p else (1, 0, 0)
               for i in indices(mask)}
    assert directions == decoded and len(directions) <= 19
    frame = [(0, 0, 0), (1, 0, 0), (0, 1, 0), E]
    assert set(frame) <= set(S)
    a, b, c = [tuple((u-v) % p for u, v in zip(Q, frame[0]))
               for Q in frame[1:]]
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
              for i in range(3)) % p
    assert det
    print("COUNTEREXAMPLE", S, "frame", frame, "det", det,
          "directions", len(directions), sorted(directions), flush=True)
    raise SystemExit

# For given T and z, the multiplicity of q=t-z*u, t,u in T, is
# exactly the overlap of -T with (q-T)/z, since t is determined by u.
v = np.arange(n, dtype=np.int16)
z = np.arange(1, p, dtype=np.int16)[None, None, :]
x, y = v % p, v // p
keys = ((x[:, None, None] - z*x[None, :, None]) % p
        + p*((y[:, None, None] - z*y[None, :, None]) % p)
        + n*(z-1))
assert keys.shape == (n, n, p-1)

def extend(state, slopes, stats):
    ids = list(indices(state))
    T = [(*xy[i], 0) for i in ids]
    m = len(T)
    need = 18-m                       # additional points beyond e3
    B = 18-slopes.bit_count()         # D(T) also contains the x-axis
    h = np.bincount(keys[np.ix_(ids, ids, range(p-1))].ravel(),
                    minlength=n*(p-1))
    assert h[0] == m and int(h.sum()) == (p-1)*m*m
    qs = np.flatnonzero(h >= 2*m-B)
    assert qs[0] == 0                 # e3 itself, not a further choice
    qs = qs[1:]
    stats["overlap_Q"] += len(qs)
    if len(qs) < need:
        return
    stats["enough_overlap"] += 1
    base = bit[n+p] | (slopes << n)
    for t in T:
        base |= bit[direction(t, E)]
    assert base.bit_count() == 19-B+m
    pool = []
    for j in qs.tolist():
        Q = (*xy[j % n], j//n+1)
        mask = base
        for t in T:
            mask |= bit[direction(t, Q)]
        assert mask.bit_count() == 19-B + 2*m-int(h[j])
        mask |= bit[direction(E, Q)]
        if mask.bit_count() <= 19:
            pool.append((Q, mask))
    if len(pool) < need:
        return
    stats["enough_full_single"] += 1
    chosen = []

    def dfs(pool, left):
        stats["dfs_nodes"] += 1
        for i in range(len(pool)-left+1):
            Q, mask = pool[i]
            chosen.append(Q)
            if left == 1:
                certify(T+[E]+chosen, mask)
            child = []
            for R, rmask in pool[i+1:]:
                union = mask | rmask | bit[direction(Q, R)]
                if union.bit_count() <= 19:
                    child.append((R, union))
            if len(child) >= left-1:
                dfs(child, left-1)
            chosen.pop()

    dfs(pool, need)

def axis_classes(k):
    classes = set()
    for tail in combinations(range(2, p), k-2):
        A = (0, 1, *tail)
        classes.add(min(tuple(sorted((t-a)*inv[(b-a) % p] % p for t in A))
                        for a in A for b in A if a != b))
    return sorted(classes)

# The horizontal direction is always present; other planar directions
# are encoded by dx/dy. A zero mask entry means horizontal.
pair = [[0 if y == Y else bit[(x-X)*inv[(y-Y) % p] % p]
         for X, Y in xy] for x, y in xy]
line = [[sum(bit[p*y+(c+d*y) % p] for y in range(p))
         for c in range(p)] for d in range(p)]
through = [[line[d][(x-d*y) % p] for d in range(p)] +
           [((1 << p)-1) << (p*y)] for x, y in xy]

def search_axis(A, cap):
    k = len(A)
    aut = [(a, b) for b in A for u in A if u != b
           for a in [(u-b) % p] if {(a*t+b) % p for t in A} == set(A)]
    axis = sum(bit[t] for t in A)
    fixed = axis | bit[p]             # e2 has planar index p
    seed = sum(bit[(-t) % p] for t in A)
    extra = [d for d in range(p) if not (seed & bit[d])]
    required = {}
    for w in range(p+1, n):
        mask = pair[w][p]
        for t in A:
            mask |= pair[w][t]
        required[w] = mask

    stats, by_m = Counter(), Counter()
    for s in range(k, cap+1):
        sizes = {m for m in range(k+1, p) if any(
            k + (p-k+r-1)//r <= m and p-m >= r-1
            and s <= 18-max(m, (r-1)*k)
            for r in range(2, 18//k+1))}
        if not sizes:
            continue
        lo, hi = min(sizes), max(sizes)
        seen = set()
        raw = 0

        def process(state, M):
            nonlocal raw
            raw += 1
            by_m[state.bit_count()] += 1
            if state in seen:
                return
            # Re-mark any off-axis point as e2, and allow every
            # automorphism of A. These planar maps extend fixing e3.
            off = [xy[j] for j in indices(state ^ axis)]
            for a, b in aut:
                for u, h in off:
                    f = inv[h]
                    shear = -(a*u+b)*f % p
                    image = axis
                    for x, y in off:
                        image |= bit[(a*x+b+shear*y) % p + p*(f*y % p)]
                    seen.add(image)
            assert state in seen
            stats["outside_orbits"] += 1
            extend(state, M, stats)

        for ds in combinations(extra, s-k):
            M = seed | sum(bit[d] for d in ds)
            forbidden = ~M
            V = [w for w, req in required.items() if not (req & forbidden)]
            N = len(V)
            if k+1+N < lo:
                continue
            adj, bad = [], []
            earlier = fixed
            for i, w in enumerate(V):
                row = pair[w]
                adj.append(sum(1 << j for j in range(i+1, N)
                               if not (row[V[j]] & forbidden)))
                bad.append([L for L in through[w] if (L & earlier).bit_count() >= k])
                earlier |= bit[w]
            path = []

            def cores(candidates, state, m, used):
                if m in sizes and used == M:
                    process(state, M)
                if m == hi:
                    return
                while candidates and m+candidates.bit_count() >= lo:
                    b = candidates & -candidates
                    candidates ^= b
                    i = b.bit_length()-1
                    if any((state & L).bit_count() >= k for L in bad[i]):
                        continue
                    w = V[i]
                    new = used | required[w]
                    if new != M:
                        row = pair[w]
                        for u in path:
                            new |= row[u]
                    path.append(w)
                    cores(candidates & adj[i], state | bit[w], m+1, new)
                    path.pop()

            cores((1 << N)-1, fixed, k+1, seed)
        # Every marked core is generated exactly once, at its actual
        # direction mask; the affine-orbit expansions must agree.
        assert raw == len(seen), (A, s, raw, len(seen))
    stats["marked_cores"] = sum(by_m.values())
    return len(aut), by_m, stats

labels = ["marked_cores", "outside_orbits", "overlap_Q", "enough_overlap",
          "enough_full_single", "dfs_nodes"]
print("Columns:", labels, "; overlap and DFS statistics count orbit representatives",
      flush=True)
for k, cap in [(3, 9), (4, 9), (5, 8)]:
    classes = axis_classes(k)
    total, sizes = Counter(), Counter()
    mass = 0
    for A in classes:
        stabilizer, by_m, stats = search_axis(A, cap)
        mass += p*(p-1)//stabilizer
        total.update(stats)
        sizes.update(by_m)
        print("axis", A, "cores_by_m", sorted(by_m.items()),
              "counts", [stats[t] for t in labels], flush=True)
    assert mass == comb(p, k)
    print("EXHAUSTED", k, "axis_classes", len(classes), "orbit_mass", mass,
          "cores_by_m", sorted(sizes.items()), "counts", [total[t] for t in labels],
          "19-point survivors", 0, flush=True)
```
