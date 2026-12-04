```python
from itertools import permutations, combinations
from collections import Counter
from math import factorial, prod
import hashlib
import numpy as np

# Index the 8! circularly lifted orders by (rep, phase, rotation).
# All positions in the code are zero-based; token labels are one-based.
def rot(w, k):
    k %= len(w)
    return w[k:] + w[:k]

reps = [(1,) + p for p in permutations(range(2, 8))]
rid = {p: i for i, p in enumerate(reps)}

def canonical(w):
    q = rot(w, w.index(8) + 1)[:-1]
    h = q.index(1)
    return rid[rot(q, h)], h

def word(i, h):
    return rot(reps[i], -h) + (8,)

def swap(w, a, b):
    v = list(w)
    v[a], v[b] = v[b], v[a]
    return tuple(v)

t8 = list(combinations(range(8), 2))
unit = tuple(range(8))
moves = {swap(unit, *t) for t in t8}
moves |= {swap(swap(unit, *t), *s) for t in t8 for s in t8 if t != s}
assert len(moves) == 350

# Conflict graph on the 720 reps: a shared group must work at all seven
# phases and at all eight possible locations of token 8. Rotation of all
# eight positions preserves transposition distance, so anchor the first 8.
bad0 = set()
for h in range(7):
    w = word(0, h)
    for d in moves:
        j, k = canonical(tuple(w[x] for x in d))
        if k == h:
            assert j != 0
            bad0.add(j)
bad = np.zeros((720, 720), dtype=bool)
for i, p in enumerate(reps):
    for j in bad0:
        bad[i, rid[tuple(p[x-1] for x in reps[j])]] = True
assert np.array_equal(bad, bad.T)
print("rep graph degree", len(bad0), flush=True)

rng = np.random.Generator(np.random.PCG64(3607))
for attempt in range(128):
    groups = rng.permutation(720).reshape(90, 8)
    swaps = 0
    while True:
        dirty = np.argwhere(np.triu(bad[groups[:, :, None], groups[:, None, :]], 1))
        if not len(dirty):
            break
        changed = False
        for z in rng.permutation(len(dirty)):
            g, a, b = map(int, dirty[z])
            for i in (a, b):
                v = groups[g, i]
                keep = np.delete(groups[g], i)
                okay = ~bad[groups[:, :, None], keep].any(axis=2)
                nbad = bad[v, groups]
                okay &= (nbad.sum(axis=1)[:, None] - nbad == 0)
                okay[g] = False
                choices = np.flatnonzero(okay)
                if len(choices):
                    u, j = divmod(int(rng.choice(choices)), 8)
                    groups[g, i], groups[u, j] = groups[u, j], v
                    changed = True
                    swaps += 1
                    break
            if changed:
                break
        if not changed:
            break
    if not len(dirty):
        break
else:
    raise RuntimeError("no balanced coloring found")
group = np.empty(720, dtype=int)
group[groups.ravel()] = np.repeat(np.arange(90), 8)
digest = hashlib.sha256(groups.astype("<u2").tobytes()).hexdigest()
print("packing attempt, swaps, SHA256 ordered uint16-LE reps:", attempt, swaps, digest)

# A physical permutation rho on 36 positions, acting freely on the 630
# unordered marker slots. Phase is thus transported by an induced S36 map.
edges = list(combinations(range(36), 2))
def rho(i):
    return i if i == 35 else 7*(i//7) + (i+1)%7
def rhoedge(e):
    return tuple(sorted(map(rho, e)))
rows, seen = [], set()
for e in edges:
    if e not in seen:
        orbit = [e]
        for _ in range(6):
            orbit.append(rhoedge(orbit[-1]))
        assert len(set(orbit)) == 7 and rhoedge(orbit[-1]) == e
        rows.append(orbit)
        seen.update(orbit)
assert len(rows) == 90

def base(w):
    i, h = canonical(w)
    return rows[group[i]][h]

# Independent certificate in S8: within one slot the closed
# transposition neighborhoods must be disjoint, including their centers.
balls = {e: set() for e in edges}
# hist[label, position, slot] also tests every exchange, not just 1 <-> 8.
hist = np.zeros((8, 8, 630), dtype=np.int16)
eid = {e: i for i, e in enumerate(edges)}
for w in permutations(range(1, 9)):
    e = base(w)
    B = {w} | {swap(w, *t) for t in t8}
    assert len(B) == 29 and balls[e].isdisjoint(B)
    balls[e].update(B)
    for p, x in enumerate(w):
        hist[x-1, p, eid[e]] += 1
print("closed ball sizes per slot:", sorted(Counter(map(len, balls.values())).items()))
print("exchanged 1/8 fixed-position histogram:", sorted(Counter(map(int, hist[0].ravel())).items()))
assert (hist == 8).all()
# For each deleted block pattern and requested slot, fixing the three-
# through six-symbol blocks leaves precisely seven free labels. Physical
# transport below depends only on the eight-star skeleton, so factors out.
print("Young count, original AND exchanged:", 8 * factorial(6)**4 * factorial(3))

def parity(w):
    return sum(a > b for a, b in combinations(w, 2)) & 1

identity = tuple(range(1, 35))
def make_tables(seed):
    r = np.random.Generator(np.random.PCG64(seed))
    # P[position, token] is a permutation of the 36 physical positions.
    return r.permuted(np.broadcast_to(np.arange(36), (34, 26, 36)), axis=2)

def slot(w, P):
    a, b = base(tuple(x for x in w if x <= 8))
    for k, x in enumerate(w):
        if x > 8:
            pi = P[k, x-9]
            a, b = int(pi[a]), int(pi[b])
    return tuple(sorted((a, b)))

def center(w, P):
    a, b = slot(w, P)
    v = list(w)
    v.insert(a, 35)
    v.insert(b, 36)
    v = tuple(v)
    return swap(v, a, b) if parity(v) else v

def decode(v):
    return tuple(x for x in v if x <= 34)

def cycles_from_delta(e, f):
    # delta e = f under the paper's right action: delta(i) = e^{-1}(f(i)).
    d = tuple(e.index(x) for x in f)
    done, cs = set(), []
    for i in range(36):
        if i not in done:
            j, c = i, []
            while j not in done:
                done.add(j)
                c.append(j+1)
                j = d[j]
            if len(c) > 1:
                cs.append(tuple(c))
    return cs

# For each table test an odd parent obtained from the identity-word
# center by one position swap. Its other selected parents are SAT
# witnesses for e(decode(delta e)) = delta e.
ts = list(combinations(range(36), 2))
for seed in (36, 630, 3607, 3608):
    P = make_tables(seed)
    e = center(identity, P)
    cache = {identity: e}
    found = None
    tested = 0
    for s in ts:
        odd = swap(e, *s)
        for t in ts:
            if t == s:
                continue
            f = swap(odd, *t)
            w = decode(f)
            if w not in cache:
                cache[w] = center(w, P)
            tested += 1
            if cache[w] == f:
                cs = cycles_from_delta(e, f)
                assert sorted(map(len, cs)) in ([3], [2, 2])
                assert e != f and not parity(e) and not parity(f)
                assert swap(e, *s) == swap(f, *t)
                found = (tuple(i+1 for i in s), tuple(i+1 for i in t), cs)
                break
        if found:
            break
    print("table seed, ordered tests, collision (one-based s,t,delta):", seed, tested, found)
    if found:
        print("  e =", e, "\n  f =", f)
```

