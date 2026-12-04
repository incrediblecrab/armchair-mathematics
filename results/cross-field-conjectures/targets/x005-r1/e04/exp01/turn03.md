```python
from functools import lru_cache
from itertools import combinations
from hashlib import sha256
from struct import pack
from collections import Counter

TERM = 0x7fff
COL = tuple(sum(1 << h for h in range(16) if h & (1 << a)) for a in range(4))

def words(p=()):
    if len(p) == 8:
        yield p
    else:
        for a in range(min(4, max(p, default=-1) + 2)):
            if p.count(a) < 2:
                yield from words(p + (a,))

def matched(rest):
    if not rest:
        yield ()
    else:
        i = rest[0]
        for j in rest[1:]:
            for q in matched(tuple(x for x in rest if x != i and x != j)):
                yield ((i, j),) + q

def norm(xs):
    return tuple(sorted(set(xs)))

@lru_cache(None)
def lattice(gens):
    a = list(gens)
    seen = set(a)
    for i, x in enumerate(a):
        for j in range(i):
            y = a[j]
            for z in (x & y, x | y):
                if z not in seen:
                    seen.add(z)
                    a.append(z)
    return tuple(sorted(a))

def audit(o):
    past = [0]
    for a in o:
        past.append(past[-1] | (1 << a))
    domain = [sum(1 << h for h in range(16) if h & ~p == 0) for p in past]

    # Integer enumeration: add the immediately preceding occurrence to a
    # suffix, projecting all exits onto masks possible at the earlier cut.
    def fast(i, gens, suffix):
        if i < 0:
            yield suffix
            return
        a, d = o[i], domain[i]
        ts = set()
        for w in lattice(gens):
            z = w & COL[a]
            ts.add((z | (z >> (1 << a))) & d)
        old = tuple(x & d for x in gens)
        for t in sorted(ts):
            yield from fast(i-1, norm(old+(t,)), (t,)+suffix)

    keys = set()
    for k in fast(7, (TERM,), ()):
        assert k not in keys, ("duplicate integer key", o, k)
        keys.add(k)
    total = len(keys)

    # Independent reference: explicitly represent a history by its set
    # of color names. Omit only histories with an irrevocably missing color
    # or all four already present; reinsert their forced truth values.
    colors = frozenset(range(4))
    masks = tuple(frozenset(a for a in colors if h >> a & 1) for h in range(16))
    possible = [frozenset(h for h in masks if h <= set(o[:i])) for i in range(9)]
    dead = [frozenset(h for h in possible[i] if colors - (h | set(o[i:])))
            for i in range(9)]
    live = [possible[i] - dead[i] - {colors} for i in range(9)]
    weights = {h: 1 << idx for idx,h in enumerate(masks)}

    @lru_cache(None)
    def bits(S):
        return sum(weights[h] for h in S)

    @lru_cache(None)
    def dnf(X):
        meets = set()
        for x in X:
            meets.update([x & y for y in meets] + [x])
        joins = set()
        for t in meets:
            joins.update([t | y for y in joins] + [t])
        return frozenset(joins)

    @lru_cache(None)
    def slowgap(i, exits):
        small = frozenset(x & live[i] for x in exits)
        return tuple(sorted((x | dead[i] for x in dnf(small)), key=bits))

    @lru_cache(None)
    def preceding(i, G):
        singleton = {o[i-1]}
        return tuple(sorted(set(frozenset(h for h in possible[i-1]
                                          if h | singleton in w) for w in G), key=bits))

    @lru_cache(None)
    def fastgap(i, suffix):
        return lattice(norm(x & domain[i] for x in (TERM,) + suffix))

    digest = sha256()
    gapids = {}
    gap_digest = sha256()
    def gapid(g):
        if g not in gapids:
            gapids[g] = len(gapids)
            gap_digest.update(pack("<H", len(g)) + pack("<"+"H"*len(g), *g))
        return gapids[g]

    def slow(i, suffix, checked_gaps):
        exits = frozenset((possible[i] - {colors},) + suffix)
        G = slowgap(i, exits)
        k = tuple(map(bits, suffix))
        g = tuple(map(bits, G))
        want = fastgap(i, k)
        assert g == want, ("gap discrepancy", o, i, k, g, want)
        gids = (gapid(g),) + checked_gaps
        if not i:
            assert k in keys, ("missing integer key or duplicate reference key", o, k)
            keys.remove(k)
            digest.update(pack("<8H9I", *k, *gids))
        else:
            for t in preceding(i, G):
                slow(i-1, (t,)+suffix, gids)

    slow(8, (), ())
    assert not keys, ("omitted reference key", o, min(keys) if keys else None)
    digest.update(gap_digest.digest())
    return total, len(gapids), digest.digest()

orders = sorted(words())
other = sorted(tuple(next(a for a, pair in enumerate(q) if i in pair)
                     for i in range(8)) for q in matched(tuple(range(8))))
assert orders == other and len(set(orders)) == 105
rows, H = [], sha256()
for o in orders:
    n, g, d = audit(o)
    rows.append(("".join(str(a+1) for a in o), n, g))
    H.update(bytes(o) + d)
N = sum(r[1] for r in rows)
print("independent occurrence orders:", len(rows))
print("canonical prefix-restricted entry keys:", N, "difference from 111869:", N-111869)
print("complete per-key gap vectors compared:", N, "gap positions:", 9*N)
print("range (word, keys, distinct gaps):", min(rows,key=lambda x:x[1]), max(rows,key=lambda x:x[1]))
print("first/last five:", rows[:5], rows[-5:])
print("key/gap SHA256:", H.hexdigest())
```
