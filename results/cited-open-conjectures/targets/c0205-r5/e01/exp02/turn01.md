```python
from itertools import combinations, product
from math import comb

HEAVY = ((2, 0), (2, 1), (3, 0))  # orbit labels X0,X1,Y0,Y1


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def profiles(k, m, f):
    # X internal arcs, or the transpose of Y internal arcs.
    # Entry 2*i+j is the mask of shifts from orbit i to orbit j.
    rows = []
    for i in range(2):
        rows.append([
            (a, b) for a, b in product(range(1 << m), repeat=2)
            if not ((a, b)[i] & 1)
            and a.bit_count() + b.bit_count() == k - (i == f)
        ])
    return [r + s for r, s in product(*rows)
            if r[0].bit_count() + s[0].bit_count() == k - 1]


def local_cuts(profs, k, m):
    # For each ordered cut P -> Q on one shore, compute a bitset of
    # precisely the profiles with no internal arc crossing that cut.
    n = 2 * m
    allp = (1 << len(profs)) - 1
    absent = [[sum(1 << i for i, p in enumerate(profs)
                   if not (p[j] >> d & 1)) for d in range(m)]
              for j in range(4)]
    single = []
    for u in range(n):
        row = [allp] * (1 << n)
        for q in range(1, 1 << n):
            b = q & -q
            v = b.bit_length() - 1
            row[q] = row[q ^ b] & absent[2 * (u // m) + v // m][(v-u) % m]
        single.append(row)
    result = [[] for _ in range(k)]
    full = (1 << n) - 1
    for z in range(k):
        for deleted in combinations(range(n), z):
            live = full ^ sum(1 << v for v in deleted)
            p = live
            while True:
                q = live ^ p
                a = allp
                for u in bits(p):
                    a &= single[u][q]
                    if not a:
                        break
                if a:
                    result[z].append((p, q, a))
                if not p:
                    break
                p = (p - 1) & live
    return result


def direct_audit(k, m, example):
    f, g, s, xp, yp = example
    n = 4*m
    adj = [0]*n

    def orbit(i, j, d, transpose=False):
        for a in range(m):
            u, v = i*m+a, j*m+(a+d) % m
            if transpose:
                u, v = v, u
            assert u != v and not adj[u] & (1 << v)
            adj[u] |= 1 << v

    for j in range(4):
        for d in bits(xp[j]):
            orbit(j//2, j%2, d)
        for d in bits(yp[j]):
            orbit(2+j//2, 2+j%2, d, True)
    for i, j in HEAVY:
        orbit(i, j, 0)
    orbit(f, 2+g, s)
    rev = [sum(1 << u for u in range(n) if adj[u] >> v & 1)
           for v in range(n)]
    assert all((adj[v].bit_count(), rev[v].bit_count()) ==
               ((k, k+1) if v < 2*m else (k+1, k)) for v in range(n))
    full = (1 << n) - 1
    deletions = [(ds, full ^ sum(1 << v for v in ds))
                 for z in range(k) for ds in combinations(range(n), z)]

    def reach(graph, seed, live):
        seen = front = seed
        while front:
            nxt = 0
            for u in bits(front):
                nxt |= graph[u]
            front = nxt & live & ~seen
            seen |= front
        return seen

    for _, live in deletions:
        seed = live & -live
        assert reach(adj, seed, live) == reach(rev, seed, live) == live
    witnesses = []
    for i, j in HEAVY:
        u, v = i*m, j*m
        h = adj.copy()
        h[u] ^= 1 << v
        witness = None
        for ds, live in deletions:
            if u in ds or v in ds:
                continue
            p = reach(h, 1 << u, live)
            if not p & (1 << v):
                witness = (ds, tuple(bits(p)))
                break
        witnesses.append(witness)
    return len(deletions), witnesses


def search(k, m):
    prof = [profiles(k, m, f) for f in range(2)]
    local = [local_cuts(p, k, m) for p in prof]
    lo = (1 << m) - 1
    allowed = [[tuple(s for s in range(m)
                      if not ((((p << s) | (p >> (m-s))) & lo) & q))
                for q in range(1 << m)] for p in range(1 << m)]
    # Edge bits are grouped by heavy orbit, then by coordinate.
    # Accept no crossing heavy edge, or just one representative at coordinate 0.
    crossing = {0: 0, 1: m, 1 << m: 2*m, 1 << (2*m): 3*m}
    hist = [0]*4
    best, example = -1, None
    tested = 0

    for f, g in product(range(2), repeat=2):
        nx, ny = len(prof[f]), len(prof[g])
        tested += m*nx*ny
        yfull = (1 << ny) - 1
        unions = {}
        for zx in range(k):
            # The stored Y profile is transposed, so swap its P and Q.
            ys = []
            for q, p, mask in local[g][k-1-zx]:
                p0, p1 = p & lo, p >> m
                ys.append((p0 | (p0 << m) | (p1 << (2*m)),
                           (q >> (g*m)) & lo, p.bit_count(), mask))
            for p, q, xm in local[f][zx]:
                q0, q1 = q & lo, q >> m
                heads = q0 | (q1 << m) | (q0 << (2*m))
                forward = allowed[(p >> (f*m)) & lo]
                pc = p.bit_count()
                acc = unions.get(xm)
                if acc is None:
                    acc = unions[xm] = [0]*(4*m)
                for tails, qg, yc, ym in ys:
                    if not 0 < pc+yc < 4*m-k+1:
                        continue
                    off = crossing.get(heads & tails)
                    if off is not None:
                        for s in forward[qg]:
                            acc[off+s] |= ym

        # tab[0:m] marks failure of connectivity. The other three blocks
        # mark a cut witnessing failure after deleting a heavy representative.
        tab = [[0]*nx for _ in range(4*m)]
        for xm, values in unions.items():
            indices = list(bits(xm))
            for j, ym in enumerate(values):
                if ym:
                    row = tab[j]
                    for i in indices:
                        row[i] |= ym
        for s in range(m):
            for i in range(nx):
                good = yfull & ~tab[s][i]
                heavy = [tab[b*m+s][i] for b in (1, 2, 3)]
                for pat in range(8):
                    a = good
                    for j, h in enumerate(heavy):
                        a &= h if pat >> j & 1 else ~h
                    score = pat.bit_count()
                    hist[score] += a.bit_count()
                    if a and score > best:
                        best = score
                        yi = (a & -a).bit_length()-1
                        example = (f, g, s, prof[f][i], prof[g][yi])

    print("k,m =", (k, m), "profiles by forward endpoint =", list(map(len, prof)),
          "normalized candidates =", tested, "not strongly k-connected =", tested-sum(hist),
          "strongly k-connected by #critical heavy orbits [0,1,2,3] =", hist, flush=True)
    if example is not None:
        count, witnesses = direct_audit(k, m, example)
        assert count == sum(comb(4*m, z) for z in range(k))
        assert sum(w is not None for w in witnesses) == best
        print("best example (f,g,s,X shift masks,transposed Y shift masks) =", example,
              "directly checked deletion sets =", count,
              "heavy witnesses (deleted vertices, reachable vertices) =", witnesses, flush=True)


for params in ((3, 3), (3, 4), (4, 4)):
    search(*params)
```
