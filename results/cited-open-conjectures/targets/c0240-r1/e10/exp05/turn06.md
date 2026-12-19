```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

# A rank-seven period compresses to seven free coordinates P. A strict
# win then needs nine residual omissions, with each pairwise union in a
# residual host of size three. Take a nine-element initial downset.
def minimum_hosts(a, edges):
    F = [0] + [1 << i for i in range(a)] + list(edges)
    unions = {x | y for x, y in combinations_with_replacement(F, 2)}
    assert len(F) == 9 and all(z.bit_count() <= 3 for z in unions)
    forced = {z for z in unions if z.bit_count() == 3}
    pairs = sorted(z for z in unions if z.bit_count() == 2
                   and not any(z & ~h == 0 for h in forced))
    # A host using outside coordinates can be enlarged on the support
    # to a triple for this covering problem, without losing any pair.
    triples = [sum(1 << x for x in t) for t in combinations(range(a), 3)]
    cover = [sum(1 << i for i, p in enumerate(pairs) if not p & ~h)
             for h in triples]
    options = [[j for j, c in enumerate(cover) if c >> i & 1]
               for i in range(len(pairs))]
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
        for j in sorted(options[i], key=lambda j: -(cover[j] & left).bit_count()):
            tail = search(left & ~cover[j], k-1)
            if tail is not None:
                return (triples[j],) + tail
        return None

    for k in range(len(pairs)+1):
        more = search((1 << len(pairs))-1, k)
        if more is not None:
            H = sorted(forced | set(more))
            assert all(any(not z & ~h for h in H) for z in unions)
            return len(H), H
    raise AssertionError("uncovered pair")

# A residual member of size three forces all members inside that
# triple. Otherwise there are a singletons and 8-a pairwise-meeting
# edges. Such an edge family is a star or a triangle, so its degree
# sequence, including isolated vertices, determines its isomorphism type.
profiles = {}
for a in range(1, 9):
    pairs = [sum(1 << i for i in e) for e in combinations(range(a), 2)]
    for E in combinations(pairs, 8-a):
        if any(not x & y for x, y in combinations(E, 2)):
            continue
        deg = tuple(sorted(sum(bool(x & (1 << i)) for x in E) for i in range(a)))
        if (a, deg) not in profiles:
            profiles[a, deg] = minimum_hosts(a, E)
for (a, deg), (num, _) in sorted(profiles.items()):
    print("singletons", a, "edge degrees", deg, "minimum distinct hosts", num)
tmin = min(n for n, _ in profiles.values())

# T = {t : P subset D+t}. Then P-T subset D. By Kneser, for
# h=|stab(P-T)|, h*(ceil(7/h)+ceil(|T|/h)-1) <= 10.
ceil = lambda a, b: (a+b-1)//b
cases = [(t, h) for t in range(tmin, 11) for h in range(1, 11)
         if h*(ceil(7,h)+ceil(t,h)-1) <= 10]
print("minimum shifts", tmin, "Kneser-admissible (|T|,h)", cases, flush=True)
assert all(h >= 7 and t <= h for t, h in cases)

# P-T is a union of h-cosets. Since 2h>10, it is one full coset,
# so T lies in one coset of the stabilizer. Up to translation it
# suffices to check all h shifts, even if T uses fewer. Give the
# full host core a fixed binary basis and test the 10-h outside
# coordinates in complementary dimensions.
def partitions(s, low=1):
    if s == 0:
        yield ()
    for i in range(low, s+1):
        for tail in partitions(s-i, i):
            yield (i,) + tail

def arrangements(h, sizes):
    if not sizes:
        yield ()
        return
    for rest in arrangements(h, sizes[1:]):
        for points in combinations(range(1, h), sizes[0]-1):
            yield ((0,) + points,) + rest

def certificate(h, A):
    d = sum(map(len, A))
    assert d + h == 10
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
        opts, x = min(((available(z), z) for z in unassigned),
                      key=lambda pair: (len(pair[0]), pair[1]))
        for v in opts:
            nxt = spans.copy()
            for t in inc[x]:
                nxt[t] = spans[t] | {z ^ v for z in spans[t]}
            col[x] = v
            if fill(unassigned - {x}, nxt):
                return True
            del col[x]
        return False

    assert fill(set(coords), [{0} for _ in shifts]), (h, A)
    for H in shifts:
        columns = [1 << j for j in range(h)] + [col[x] << h for x in H]
        span = {0}
        for v in columns:
            span |= {z ^ v for z in span}
        assert len(columns) == 10 and len(span) == 1024
    if h == 7 and A == ((0, 1, 3),):
        print("h=7, outside {0,1,3}: outside columns in residue order",
              [col[0, i] for i in range(7)])
    return len(shifts)

checks = models = 0
for h in sorted({h for _, h in cases}):
    counts = Counter()
    for sizes in partitions(10-h):
        for A in arrangements(h, sizes):
            checks += certificate(h, A)
            counts[sizes] += 1
            models += 1
    print("h", h, "normalized outside orbit profiles and counts", sorted(counts.items()))
print("outside models", models, "verified full rank-10 translates", checks, flush=True)
```
