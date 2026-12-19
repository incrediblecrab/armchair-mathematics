```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from random import Random
from time import monotonic
import numpy as np

start = monotonic()
xy = [divmod(z, 14) for z in range(196)]
par = [2*(x % 2) + y % 2 for x, y in xy]
proj = [[(y-d*x) % 7 if d < 7 else x % 7 for x, y in xy] for d in range(8)]
sing = [tuple(int(i == a)+int(i == b) for i in range(4))
        for a, b in combinations_with_replacement(range(4), 2)]

@lru_cache(None)
def plans(m):
    out = []
    for p in product(*(range(min(12, k//2)+1) for k in m)):
        if sum(p) == 12 and any(
            all(2*p[i]+s[i] <= m[i] for i in range(4))
            and len({(p[i]+s[i]) % 2 for i in range(4)}) == 1 for s in sing):
            out.append(p)
    return tuple(out)

@lru_cache(None)
def tab(h):
    best = {0: 0}
    for v in h:
        nxt = {}
        for a, mx in best.items():
            for j in range(min(v//2, 6-a)+1):
                nxt[a+j] = min(nxt.get(a+j, 8), max(mx, v-2*j))
        best = nxt
    m = sum(h)
    out = [0]*(min(12, m//2)+1)
    for a, mx in best.items():
        r = m-2*a
        for b in range(min(6, r//2, r-mx)+1):
            out[a+b] |= 1 << a
    return tuple(out)

@lru_cache(None)
def plus(u, v):
    return sumset_bits(u, v) & 127

def sumset_bits(u, v):
    res = 0
    while u:
        l = u & -u
        res |= v << (l.bit_length()-1)
        u -= l
    return res

@lru_cache(maxsize=40000)
def passes(h):
    t = [tab(v) for v in h]
    return any(plus(plus(t[0][i], t[1][j]), plus(t[2][k], t[3][l])) & 64
               for i, j, k, l in plans(tuple(map(sum, h))))

def ndir(A):
    n = 0
    for row in proj:
        h = [[0]*7 for _ in range(4)]
        for z in A:
            h[par[z]][row[z]] += 1
        n += bool(passes(tuple(tuple(sorted(v)) for v in h)))
    return n

back = np.array([[14*((u-x) % 14)+(v-y) % 14 for u, v in xy]
                 for x, y in xy], dtype=np.intp)

def exact(ids, points):
    D = np.zeros((15, 196), dtype=np.int64)
    D[0, 0] = 1
    prefixes = [D.astype(bool)]
    for i, v in enumerate(ids, 1):
        j = min(14, i)
        # Descending cardinalities; advanced indexing snapshots the RHS.
        D[j:0:-1] += D[j-1::-1, back[points[v]]]
        prefixes.append(D.astype(bool))
    assert int(D[14].sum()) == comb(29, 14)
    val = int(D[14, 0])
    if not val:
        return val, []
    j, target, W = 14, 0, []
    for i in range(28, -1, -1):
        if not prefixes[i][j, target]:
            v = ids[i]
            W.append(v)
            target = back[points[v], target]
            j -= 1
            assert prefixes[i][j, target]
    assert j == target == 0 and len(set(W)) == 14
    assert all(sum(xy[points[v]][k] for v in W) % 14 == 0 for k in (0, 1))
    return val, W

# Exhaust all 29-subsets supported on five parallel seven-point lines,
# each line in one parity fiber. In a fixed direction there are 28 lines:
# q = 7*(parity label) + (y mod 7). Any 29-set needs all five of its lines.
G = [tuple(7*p[q//7]+(a*(q % 7)+b) % 7 for q in range(28))
     for p in permutations(range(4)) for a in range(1, 7) for b in range(7)]
supports = defaultdict(list)
seen = set()
for t in combinations(range(28), 5):
    if t not in seen:
        orbit = {tuple(sorted(g[q] for q in t)) for g in G}
        seen.update(orbit)
        typ = tuple(sorted(Counter(q//7 for q in t).values(), reverse=True))
        supports[typ].append((t, len(orbit)))
assert len(seen) == comb(28, 5)
print("support type: (orbits, labelled supports)",
      {typ: (len(ts), sum(w for _, w in ts)) for typ, ts in supports.items()},
      flush=True)

# The 35-point carrier has six holes. Compress six-hole sets by common
# horizontal AGL(1,7), which preserves every carrier and every zero sum.
T = [tuple(sum(1 << ((a*x+b) % 7) for x in range(7) if m >> x & 1)
           for m in range(128)) for a in range(1, 7) for b in range(7)]

@lru_cache(None)
def options(stab, left):
    out = []
    for m in range(128):
        if m.bit_count() <= left and all(T[g][m] >= m for g in stab):
            out.append((m, tuple(g for g in stab if T[g][m] == m)))
    return tuple(out)

holes, weights = [], []
def generate(i, left, h, stab):
    if left == 0:
        holes.append(h)
        weights.append(42//len(stab))
    elif i < 5:
        for m, sg in options(stab, left):
            k = left-m.bit_count()
            if k <= 7*(4-i):
                generate(i+1, k, h | (m << (7*i)), sg)

generate(0, 6, 0, tuple(range(42)))
assert sum(weights) == comb(35, 6) and len(holes) == len(set(holes))
print("six-hole orbits, labelled:", len(holes), sum(weights), flush=True)
ha = np.array(holes, dtype=np.uint64)
hit = []
for i in range(5):
    r = ((ha >> (7*i)) & 127).astype(np.uint8)
    hit.append([int.from_bytes(np.packbits((r & w) == 0, bitorder="little").tobytes(),
                               "little") for w in range(128)])
universe = (1 << len(holes))-1

def lift(p, r):
    return r+7*((p-r) % 2)

def search(t):
    pts = [14*lift(q//14, x)+lift((q//7) % 2, q % 7) for q in t for x in range(7)]
    assert len(set(pts)) == 35
    # Images of a learned witness by x -> ax+b+cy are also valid cuts.
    acts = [tuple(T[7*(a-1)+(b+c*(q % 7)) % 7] for q in t)
            for a in range(1, 7) for b in range(7) for c in range(7)]
    h0, h1, h2, h3, h4 = hit
    rng = Random(140006+sum(q << (5*i) for i, q in enumerate(t)))
    alive = universe
    tested = Counter()
    best = None
    while alive:
        idx = alive.bit_length()-1
        hole = holes[idx]
        ids = [v for v in range(35) if not (hole >> v & 1)]
        rng.shuffle(ids)
        A = [pts[v] for v in ids]
        k = ndir(A)
        tested[k] += 1
        val, W = exact(ids, pts)
        if val == 0:
            assert k == 0
            print("COUNTEREXAMPLE:", sorted(xy[z] for z in A), "D14(0)=0", flush=True)
            raise SystemExit
        if k == 0 and (best is None or val < best[0]):
            best = (val, t, tuple((hole >> (7*i)) & 127 for i in range(5)),
                    tuple(sorted(xy[pts[v]] for v in W)))
        ws = [0]*5
        for v in W:
            ws[v//7] |= 1 << (v % 7)
        w0, w1, w2, w3, w4 = ws
        cut = 0
        for f0, f1, f2, f3, f4 in acts:
            cut |= (h0[f0[w0]] & h1[f1[w1]] & h2[f2[w2]]
                    & h3[f3[w3]] & h4[f4[w4]])
        assert (cut >> idx) & 1
        alive &= ~cut
    return tested, best

def run():
    grand = Counter()
    minblind = None
    labelled = 0
    norb = 0
    for typ in sorted(supports, key=lambda u: (-len(u), u)):
        hist = Counter()
        nb = 0
        for j, (t, mult) in enumerate(supports[typ]):
            if monotonic()-start > 260:
                print("TIME CHECK: next type/index", typ, j, "completed support orbits",
                      norb, "labelled 29-sets covered", labelled, "DP trials by directions",
                      dict(sorted(grand.items())), "minimum blind DP, support, holes, witness",
                      minblind, flush=True)
                return
            stats, cand = search(t)
            grand.update(stats)
            hist.update(stats)
            if cand is not None and (minblind is None or cand[0] < minblind[0]):
                minblind = cand
            nb += mult*comb(35, 6)
            labelled += mult*comb(35, 6)
            norb += 1
        print("finished", typ, "labelled sets", nb, "fresh DP trials by direction count",
              dict(sorted(hist.items())), "seconds", round(monotonic()-start, 1), flush=True)
    assert labelled == comb(28, 5)*comb(35, 6)
    print("ALL FIVE-PARALLEL-LINE CARRIERS:", norb, "support orbits;", labelled,
          "distinct 29-sets for fixed horizontal direction; DP trials by direction count",
          dict(sorted(grand.items())), "minimum blind DP, support, holes, witness", minblind,
          flush=True)

run()
```
