```python
from collections import Counter
from itertools import product
import base64
import zlib
import numpy as np

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def subset_images(images):
    out = [0]
    for b in images:
        out += [x | b for x in out]
    return out

def connected(A, full):
    seen = todo = 1
    while todo:
        b = todo & -todo
        new = A[b.bit_length() - 1] & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen == full

def has_p6(A, B, full):
    # pool excludes all earlier vertices and neighbors of earlier non-endpoints.
    def extend(v, depth, pool):
        nxt = A[v] & pool
        if depth == 5:
            return bool(nxt)
        rest = pool & ~B[v]
        return any(extend(w, depth + 1, rest) for w in bits(nxt))
    return extend(0, 1, full ^ 1)

def small_domination(B, full):
    # Translate one member of a minimum dominating set to the identity.
    missing = full ^ B[0]
    if not missing:
        return 1
    n = len(B)
    if any(not (missing & ~B[a]) for a in range(1, n)):
        return 2
    for a in range(1, n):
        left = missing & ~B[a]
        if any(not (left & ~B[b]) for b in range(a + 1, n)):
            return 3
    return 0

def has_dominating_c6(A, B, full):
    # Leave adjacency to the root unrestricted in pool: require it only at closure.
    def extend(v, depth, pool, dominated):
        nxt = A[v] & pool
        if depth == 5:
            return any((dominated | B[w]) == full for w in bits(nxt & A[0]))
        rest = pool & ~B[v]
        return any(extend(w, depth + 1, rest, dominated | B[w])
                   for w in bits(nxt & ~A[0]))
    return any(extend(s, 2, full ^ (1 | (1 << s)), B[0] | B[s])
               for s in bits(A[0]))

def solve_three(B, table, inverse):
    # W[a,b,c] is a pre-cop state with robber at identity. Cops are ordered
    # and repetitions are retained. The graph is regular, so N is rectangular.
    n = len(B)
    N = np.array([list(bits(row)) for row in B], dtype=np.intp)
    left = np.array([table[inverse[r]] for r in range(n)], dtype=np.intp)
    safe = np.array([not (B[0] & (1 << v)) for v in range(n)])
    W = safe[:, None, None] & safe[None, :, None] & safe[None, None, :]
    sizes = [int(W.sum())]
    while W.any():
        reply = np.zeros_like(W)
        for r in N[0]:
            p = left[r]
            reply |= W[np.ix_(p, p, p)]
        reply[0, :, :] = reply[:, 0, :] = reply[:, :, 0] = False
        # Universal quantifier over each cop's independent closed-neighborhood move.
        Q = reply
        for axis in range(3):
            T = Q.swapaxes(0, axis)
            Q = np.all(T[N], axis=1).swapaxes(0, axis)
        V = W & Q
        count = int(V.sum())
        if count == sizes[-1]:
            break
        sizes.append(count)
        W = V
    # Every initial placement is a translate of (0,b,c).
    covered = np.zeros((n, n), dtype=bool)
    for p in left:
        covered |= W[p[0]][np.ix_(p, p)]
    return bool(covered.all()), sizes, W

def experiment(name, vertices, multiply, automorphism_images, gen_checkpoint):
    n = len(vertices)
    ix = {g: i for i, g in enumerate(vertices)}
    table = [[ix[multiply(g, h)] for h in vertices] for g in vertices]
    inverse = [row.index(0) for row in table]
    pairs = [(i, inverse[i]) for i in range(1, n) if i < inverse[i]]
    assert len(pairs) == (n - 1) // 2
    pairbit = {v: 1 << j for j, pair in enumerate(pairs) for v in pair}
    # Enumerate masks in automorphism orbits and count every orbit by its actual
    # size. Check each symmetry against the entire group multiplication table.
    transforms = []
    for image in zip(*(automorphism_images(g) for g in vertices)):
        p = [ix[g] for g in image]
        assert len(set(p)) == n and p[0] == 0
        assert all(p[table[i][j]] == table[p[i]][p[j]]
                   for i in range(n) for j in range(n))
        im = [pairbit[p[a]] for a, _ in pairs]
        transforms.append((subset_images(im[:8]), subset_images(im[8:])))
    full = (1 << n) - 1
    seen = bytearray(1 << len(pairs))
    counts, orbits, by_degree, dom_hist = Counter(), Counter(), Counter(), Counter()
    games = Counter()
    first_hit = True
    for m in range(len(seen)):
        if seen[m]:
            continue
        seen[m] = 1
        orbit = [m]
        for x in orbit:
            for lo, hi in transforms:
                y = lo[x & 255] | hi[x >> 8]
                if not seen[y]:
                    seen[y] = 1
                    orbit.append(y)
        weight = len(orbit)
        def record(stage):
            counts[stage] += weight
            orbits[stage] += 1
        record("all")
        S = [v for j in bits(m) for v in pairs[j]]
        A = [sum(1 << row[s] for s in S) for row in table]
        if not connected(A, full):
            continue
        record("generating")
        B = [a | (1 << v) for v, a in enumerate(A)]
        if has_p6(A, B, full):
            continue
        record("P6-free")
        by_degree[len(S)] += weight
        d = small_domination(B, full)
        dom_hist[d or ">3"] += weight
        if d:
            continue
        record("no dominating triple")
        cycle = has_dominating_c6(A, B, full)
        if not cycle:
            record("also no dominating induced C6")
        # Also audit any masks rejected solely by the cycle filter.
        win, sizes, W = solve_three(B, table, inverse)
        games[(cycle, win, tuple(sizes))] += weight
        if win:
            record("robber wins against three")
            if first_hit:
                first_hit = False
                packed = np.packbits(W.ravel(), bitorder="little").tobytes()
                print("CERTIFICATE:", name, "mask", hex(m), "S", [vertices[v] for v in S],
                      "rooted induced P6 count", 0, "fixed-point sizes", sizes,
                      "initial placements covered", n*n, "of", n*n,
                      "W ordered (a,b,c), index (a*n+b)*n+c, little-endian bits, zlib/base64:",
                      base64.b64encode(zlib.compress(packed)).decode(), flush=True)
    assert counts["all"] == len(seen) and all(seen)
    assert counts["generating"] == gen_checkpoint
    print(name, "(masks, automorphism orbits)", flush=True)
    for s in ("all", "generating", "P6-free", "no dominating triple",
              "also no dominating induced C6", "robber wins against three"):
        print(s, counts[s], orbits[s])
    print("connected P6-free masks by degree:", sorted(by_degree.items()))
    print("their domination numbers:", dict(dom_hist))
    print("games (dominating C6?, robber wins?, fixed-point sizes):", dict(games), flush=True)

def utmul(g, h):
    x, y, z = g
    a, b, c = h
    return ((x+a) % 3, (y+b) % 3, (z+c+x*b) % 3)

def utauto(g):
    x, y, z = g
    return ((y, x, (x*y-z) % 3), ((-x) % 3, y, (-z) % 3),
            (x, (x+y) % 3, (z+x*(x-1)//2) % 3), (x, y, (z+x) % 3))

experiment("UT3(F3)", list(product(range(3), repeat=3)), utmul, utauto, 8134)

def sdmul(g, h):
    a, b = g
    c, d = h
    return ((a + (1, 3, 9)[b]*c) % 13, (b+d) % 3)

def sdauto(g):
    a, b = g
    return (((2*a) % 13, b), ((a+(0, 1, 4)[b]) % 13, b))

experiment("C13 semidirect C3", [(a,b) for b in range(3) for a in range(13)],
           sdmul, sdauto, 524211)
```
