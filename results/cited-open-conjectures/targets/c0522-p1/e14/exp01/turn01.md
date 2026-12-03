```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import pickle, time

start = time.monotonic()
E = list(combinations(range(5), 2))
P = [(0,) + p for p in permutations(range(1, 5))]
pmask = [[sum(1 << p[i] for i in range(5) if m >> i & 1)
          for m in range(32)] for p in P]
pe = [[E.index(tuple(sorted((p[i], p[j])))) for i, j in E] for p in P]
rows = [[m for m in range(32) if m.bit_count() == s] for s in range(6)]

@lru_cache(None)
def internal(h):
    ok = [False] * 32
    ok[0] = True
    for m in range(1, 32):
        i = (m & -m).bit_length() - 1
        for j in range(i + 1, 5):
            if m >> j & 1 and not h >> E.index((i, j)) & 1 and ok[m ^ (1 << i) ^ (1 << j)]:
                ok[m] = True
                break
    return tuple(ok)

@lru_cache(12000)
def signature(h, cols):
    # Bit D of entry I: rows I can be covered using precisely external
    # vertices D and internal row edges; no external-external edges used.
    if not cols:
        return tuple(map(int, internal(h)))
    old = signature(h, cols[:-1])
    shift = 1 << (len(cols) - 1)
    new = list(old)
    for I in range(1, 32):
        avail = I & ~cols[-1]
        a = 0
        while avail:
            i = avail & -avail
            avail ^= i
            a |= old[I ^ i]
        new[I] |= a << shift
    return tuple(new)

@lru_cache(None)
def disjoint_masks(n, Q):
    return sum(1 << D for D in range(1 << n) if not D & Q)

@lru_cache(160000)
def possible(h, ei, I, cols, b):
    # R consists of b ordinary B vertices and the listed active columns.
    # A witness forbids a perfect matching on R-D for EVERY D counted in F.
    F = signature(h | (1 << ei), cols)[I]
    normal = signature(h, cols)
    if not normal[I] & ~F:
        return False
    if b == 6 and F >> ((1 << len(cols)) - 1) & 1:
        return False  # R-D = B-y, which matches in the planted root
    s = I.bit_count()
    for Q in range(1 << len(cols)):
        t = s + Q.bit_count()
        if t > 5:
            continue
        take = disjoint_masks(len(cols), Q)
        for J in rows[t]:
            # Universal matchability on (R-Q) union J. Its possible
            # external remainders are also of the form R-D.
            if not (((normal[J] & take) << Q) & ~F):
                return False
    return True

def candidates(h, C, ei):
    u, v = E[ei]
    pair = (1 << u) | (1 << v)
    am = pair
    for j, (a, b) in enumerate(E):
        if h >> j & 1:
            if pair >> a & 1:
                am |= 1 << b
            if pair >> b & 1:
                am |= 1 << a
    active = tuple(sorted((30,) + tuple(c for c in C if c & pair)))
    # Six ordinary B and y all lie in U. Pad using other A vertices.
    size = 6 + len(active) + am.bit_count()
    for a in range(5):
        if size < 12 and not am >> a & 1:
            am |= 1 << a
            size += 1
    assert 12 <= size <= 14
    for I in range(32):
        if I & ~am or I & pair != pair:
            continue
        lo = max(0, 12 - I.bit_count() - 6)
        for d in range(lo, min(len(active), 12 - I.bit_count()) + 1):
            b = 12 - I.bit_count() - d
            for cols in set(combinations(active, d)):
                if possible(h, ei, I, cols, b):
                    yield I, cols, b

def matrices(cap, allowed, i=0, C=()):
    yield C
    for j in range(i, len(allowed)):
        c = allowed[j]
        if all(cap[a] for a in range(5) if c >> a & 1):
            nc = tuple(cap[a] - ((c >> a) & 1) for a in range(5))
            yield from matrices(nc, allowed, j, C + (c,))

summary = Counter()
by_h = {}
survivors = []
for h in range(1024):
    if not internal(h)[30]:
        continue
    orbit = [sum(1 << p[j] for j in range(10) if h >> j & 1) for p in pe]
    if min(orbit) != h:
        continue
    cap = [3, 2, 2, 2, 2]
    for j, (u, v) in enumerate(E):
        if h >> j & 1:
            cap[u] -= 1
            cap[v] -= 1
    if min(cap) < 0:
        continue
    aut = [pmask[j] for j, v in enumerate(orbit) if v == h]
    expose = sum(1 << a for a in range(5) if internal(h)[31 ^ (1 << a)])
    allowed = [c for c in range(1, 32) if expose & ~c]
    # The 12-set A + (B-y) + z requires z to see an exposable row.
    seen = set()
    counts = [0, 0, 0]
    for C in matrices(tuple(cap), allowed):
        if C in seen:
            continue
        seen.update(tuple(sorted(p[c] for c in C)) for p in aut)
        counts[0] += 1
        for ordinary in (True, False):
            es = [ei for ei, (u, v) in enumerate(E)
                  if not h >> ei & 1 and (u != 0) == ordinary]
            if not all(next(candidates(h, C, ei), None) is not None for ei in es):
                break
            counts[1 if ordinary else 2] += 1
        else:
            survivors.append((h, C))
    by_h[h] = tuple(counts)
    summary.update(dict(zip(("profiles", "ordinary_pass", "all_internal_pass"), counts)))

print("x=0, rows=0..4, y first in B; H[A] bit order", E)
print("necessary tests only; one shared row profile, external matching truths not yet synchronized")
print(dict(summary), "by internal H edge count:")
for t in range(6):
    vals = [v for h, v in by_h.items() if h.bit_count() == t]
    if vals:
        print(t, "row types", len(vals), "counts", tuple(map(sum, zip(*vals))))
print("surviving H[A] masks and counts:", [(h, v[2]) for h, v in by_h.items() if v[2]])
print("survivor blind-count histogram", sorted(Counter(14-len(C) for h,C in survivors).items()))
with open("root57_phase1_profiles.pickle", "wb") as f:
    pickle.dump((E, by_h, survivors), f)
print("seconds", round(time.monotonic()-start, 2))
```
