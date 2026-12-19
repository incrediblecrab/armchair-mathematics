```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic

# Keep u stationary. The remaining two cops may use v even when uv is
# an edge. Their board consists of v, the hole, and the eight v-only
# neighbors. The robber is overestimated by allowing this whole board.
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def add(a, m):
    b = 1 << len(a)
    return tuple(s | (b if m >> i & 1 else 0) for i, s in enumerate(a)) + (m,)

def pat(a, q):
    return sum(((a[x] >> y) & 1) << i
               for i, (x, y) in enumerate(combinations(q, 2)))

# All possible labeled P6's on four old + two new vertices or
# five old + one new. Projecting lets us check only paths using the new vertices.
bad1, bad2 = {}, {}
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    a = [0] * 6
    for x, y in zip(p, p[1:]):
        a[x] |= 1 << y
        a[y] |= 1 << x
    bad1.setdefault(pat(a, range(5)), set()).add(a[5] & 31)
    bad2.setdefault((pat(a, range(4)), a[4] & 15, (a[4] >> 5) & 1),
                    set()).add(a[5] & 15)

def projection(m, q):
    return sum(((m >> x) & 1) << i for i, x in enumerate(q))

@lru_cache(None)
def extensions(a):
    rows = [m for m in range(1, 1 << len(a), 2)]
    for q in combinations(range(len(a)), 5):
        b = bad1.get(pat(a, q))
        if b:
            rows = [m for m in rows if projection(m, q) not in b]
    return tuple(rows)

def experiment(t, limit):
    start = monotonic()
    hmask = (1 << t) - 1
    base = (0,) + tuple((1 << (1 + (i+1) % t)) | (1 << (1 + (i-1) % t))
                        for i in range(t))
    B = len(base)
    def h(m):
        return (m >> 1) & hmask
    def raw(i):
        return 1 | (i << 1)
    group = [tuple(sum(1 << ((d*k+r) % t) for k in bits(x))
                   for x in range(1 << t)) for d in (-1, 1) for r in range(t)]
    @lru_cache(None)
    def one(i):
        return min(g[i] for g in group)
    @lru_cache(None)
    def two(i, j, z):
        return min((min(g[i], g[j]), max(g[i], g[j]), z) for g in group)
    types = sorted({h(m) for m in extensions(base)})
    singles = sorted(set(map(one, types)))
    pairs = sorted({two(i, h(m), m >> B & 1)
                    for i in types for m in extensions(add(base, raw(i)))})
    print("C", t, "P6-admissible hole masks", types,
          "one- and two-vertex orbits", len(singles), len(pairs), flush=True)

    @lru_cache(None)
    def board(key):
        a = base
        for idx, i in enumerate(key[:2]):
            m = raw(i)
            if idx == 1:
                m |= key[2] << B
            a = add(a, m)
        return a

    # For exterior robber symbols, determine all possible edges between
    # distinct actual vertices. A pass at the same vertex is always legal.
    @lru_cache(None)
    def potential(a):
        ms = extensions(a)
        allbits = (1 << len(ms)) - 1
        rows = [allbits] * len(ms)
        for q in combinations(range(len(a)), 4):
            k = pat(a, q)
            if not any((k, s, 1) in bad2 for s in range(16)):
                continue
            projs = [projection(m, q) for m in ms]
            sets = [0] * 16
            for j, s in enumerate(projs):
                sets[s] |= 1 << j
            forbid = [sum(sets[z] for z in bad2.get((k, s, 1), ())) for s in range(16)]
            for j, s in enumerate(projs):
                rows[j] &= ~forbid[s]
        return ms, rows

    cut1, cut2 = set(), set()
    def core_win(key):
        a = board(key)
        k = len(a)
        ms, poss = potential(a)
        idx = []
        for j, m in enumerate(ms):
            if one(h(m)) in cut1:
                continue
            if any(two(i, h(m), m >> (B + x) & 1) in cut2
                   for x, i in enumerate(key[:2])):
                continue
            idx.append(j)
        F = (1 << k) - 1
        ext = sum(1 << j for j in idx)
        allr = F | (ext << k)
        N = [s | (1 << x) for x, s in enumerate(a)]
        R = N[:] + [0] * len(ms)
        for j in idx:
            m = ms[j]
            for x in bits(m):
                R[x] |= 1 << (k+j)
            es = ext & poss[j]
            if cut2:
                for q in bits(es):
                    if two(h(m), h(ms[q]), 1) in cut2:
                        es &= ~(1 << q)
            R[k+j] = m | ((es | (1 << j)) << k)
        # R is a symmetric, reflexive overapproximation of robber moves.
        cs = list(combinations(range(k), 2)) + [(x, x) for x in range(k)]
        lookup = {tuple(sorted(c)): i for i, c in enumerate(cs)}
        moves = [sorted({lookup[min(z,w), max(z,w)] for z in bits(N[x])
                         for w in bits(N[y])}) for x,y in cs]
        W = [allr & ~(R[x] | R[y]) for x,y in cs]
        depth = 0
        while all(W):
            E = []
            for s in W:
                reach = 0
                for r in bits(s):
                    reach |= R[r]
                E.append(reach)
            Z = []
            for i, s in enumerate(W):
                for d in moves[i]:
                    s &= E[d]
                    if not s:
                        break
                Z.append(s)
            depth += 1
            if Z == W:
                return None
            W = Z
        return depth

    for roundno in range(1, 30):
        result = core_win(())
        if result is not None:
            print("ROOT WIN", t, roundno, result, flush=True)
            return
        new1, new2 = set(), set()
        depths = Counter()
        for i in singles:
            if i not in cut1:
                d = core_win((i,))
                if d is not None:
                    new1.add(i)
                    depths[1,d] += 1
        cut1 |= new1
        for key in pairs:
            i,j,z = key
            if key in cut2 or one(i) in cut1 or one(j) in cut1:
                continue
            d = core_win(key)
            if d is not None:
                new2.add(key)
                depths[2,d] += 1
            if monotonic()-start > limit:
                print("TIME LIMIT", t, "finished exclusions this round",
                      sorted(new1), len(new2), flush=True)
                return
        cut2 |= new2
        surviving = [p for p in pairs if p not in cut2 and
                     not {one(p[0]), one(p[1])} & cut1]
        print("C", t, "round", roundno, "new singleton cuts", sorted(new1),
              "new pair cuts", len(new2), "remaining pair orbits", len(surviving),
              "capture depth histogram", sorted(depths.items()), flush=True)
        if not new1 and not new2:
            print("RESIDUAL", t, "singleton orbit reps", sorted(set(singles)-cut1),
                  "pair orbit reps", surviving, flush=True)
            return

for t in (4,5):
    experiment(t, 118)
```
