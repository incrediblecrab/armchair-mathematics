```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter

# Rank d-3: after compressing off the pivots, a strict win needs a
# downset of nine residual omissions, with each union in a 3-point host.
# A member of size three would contain the entire family in its power set.
# Thus there are a singletons and 8-a edges; the edges pairwise meet.
def min_hosts(a, edges):
    F = [0] + [1 << i for i in range(a)] + list(edges)
    unions = {x | y for x, y in combinations_with_replacement(F, 2)}
    forced = {z for z in unions if z.bit_count() == 3}
    pairs = [z for z in unions if z.bit_count() == 2
             and not any(z & ~h == 0 for h in forced)]
    triples = [sum(1 << x for x in t) for t in combinations(range(a), 3)]
    cover = [sum(1 << i for i, p in enumerate(pairs) if not p & ~h)
             for h in triples]
    options = [[c for c in cover if c >> i & 1] for i in range(len(pairs))]
    incident = [sum(1 << i for i, p in enumerate(pairs) if p >> v & 1)
                for v in range(a)]

    @lru_cache(None)
    def search(left, k):
        if not left:
            return ()
        if (left.bit_count() > 3*k or
            sum(((z & left).bit_count()+1)//2 for z in incident) > 3*k):
            return None
        i = (left & -left).bit_length()-1
        for c in sorted(options[i], key=lambda c: -(c & left).bit_count()):
            ans = search(left & ~c, k-1)
            if ans is not None:
                return (triples[cover.index(c)],) + ans
        return None

    for k in range(len(pairs)+1):
        more = search((1 << len(pairs))-1, k)
        if more is not None:
            H = sorted(forced | set(more))
            assert all(any(not z & ~h for h in H) for z in unions)
            return len(H), H
    raise AssertionError("uncovered pair")

profiles = {}
for a in range(1, 9):
    pairs = [sum(1 << i for i in e) for e in combinations(range(a), 2)]
    for E in combinations(pairs, 8-a):
        if any(not x & y for x, y in combinations(E, 2)):
            continue
        # A pairwise-meeting edge family is a star or a triangle.
        deg = tuple(sorted(sum(bool(x & (1 << i)) for x in E) for i in range(a)))
        if (a, deg) not in profiles:
            profiles[a, deg] = min_hosts(a, E)
for (a, deg), (num, _) in sorted(profiles.items()):
    print("singletons", a, "edge degrees", deg, "minimum distinct residual hosts", num)
tmin = min(n for n, H in profiles.values())
print("minimum over all nine-omission profiles", tmin)

# If T is the set of shifts with P-T contained in D (i.e. P lies in
# D+t for each t), Kneser's bound with H=stab(P-T) has the following
# possible orders h when |P|=7, |D|=10. T is nonempty and |T|<=10.
ceil = lambda a, b: (a+b-1)//b
print("admissible (|T|,|H|) by Kneser",
      [(t, h) for t in range(tmin, 11) for h in range(1, 11)
       if h*(ceil(7,h)+ceil(t,h)-1) <= 10])

# For these admissible h, P and T each lie in one H-coset, and D
# contains a full H-coset. Check every possible arrangement of the
# 10-h outside positions among other H-orbits. Independent translations
# within each orbit normalize its occupied subset to contain point 0.
def partitions(s, low=1):
    if s == 0:
        yield ()
    for i in range(low, s+1):
        for tail in partitions(s-i, i):
            yield (i,) + tail

def arrangements(h, sizes):
    if not sizes:
        yield ()
    else:
        for rest in arrangements(h, sizes[1:]):
            for points in combinations(range(1, h), sizes[0]-1):
                yield ((0,) + points,) + rest

def binary_certificate(h, A):
    d = sum(map(len, A))
    shifts = [tuple((j, (v+t) % h) for j, part in enumerate(A) for v in part)
              for t in range(h)]
    coords = sorted(set().union(*shifts))
    inc = {x: [t for t, H in enumerate(shifts) if x in H] for x in coords}
    col = {}

    def fill(unassigned, spans):
        if not unassigned:
            return True
        def available(x):
            bad = set().union(*(spans[t] for t in inc[x]))
            return [v for v in range(1, 1 << d) if v not in bad]
        opts, x = min((available(x), x) for x in unassigned,
                      ) if False else min(((available(z), z) for z in unassigned),
                                          key=lambda p: (len(p[0]), p[1]))
        for v in opts:
            nxt = spans.copy()
            for t in inc[x]:
                nxt[t] = spans[t] | {z ^ v for z in spans[t]}
            col[x] = v
            if fill(unassigned - {x}, nxt):
                return True
            del col[x]
        return False

    assert fill(set(coords), [{0} for _ in shifts])
    for H in shifts:
        span = {0}
        for x in H:
            span |= {z ^ col[x] for z in span}
        assert len(span) == 1 << d
    return len(shifts)

for h in range(7, 11):
    counts, checks = Counter(), 0
    for sizes in partitions(10-h):
        for A in arrangements(h, sizes):
            checks += binary_certificate(h, A)
            counts[sizes] += 1
    print("h", h, "outside orbit-size profiles and counts", sorted(counts.items()),
          "verified full-translate ranks", checks, flush=True)
```
