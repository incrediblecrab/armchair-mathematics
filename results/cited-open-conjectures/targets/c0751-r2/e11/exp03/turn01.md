```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, lcm

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def primitive(v):
    g = gcd(*v)
    if not g:
        raise ArithmeticError("zero projective vector")
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)

def dual(a, b, c):
    s, t, u, v, w, z = (b[i]*c[j] - b[j]*c[i]
                         for i, j in combinations(range(4), 2))
    return (a[1]*z-a[2]*w+a[3]*v, -a[0]*z+a[2]*u-a[3]*t,
            a[0]*w-a[1]*u+a[3]*s, -a[0]*v+a[1]*t-a[2]*s)

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])

def direction(x, y, z):
    g = gcd(x, y, z)
    if (x or y or z) < 0:
        g = -g
    return (x//g, y//g, z//g)

def edge(i, j):
    return (i, j) if i < j else (j, i)

def affine(P, S, H):
    j = next(i for i in range(4) if H[i])
    w = [dot(H, P[i]) for i in S]
    L = lcm(*map(abs, w))
    return [tuple(P[i][t]*(L//h) for t in range(4) if t != j)
            for i, h in zip(S, w)]

def explicit_check(A, D, exceptional):
    n = {d: len({cross(d, p) for p in A}) for d in D}
    assert all(n[d] == 12-r for d, r in D.items())
    nh = dict(sorted(Counter(n.values()).items()))
    if exceptional:
        U = {primitive(cross(d, e)) for d, e in combinations(D, 2)}
        counts = {u: len({dot(u, p) for p in A}) for u in U}
        return nh, dict(sorted(Counter(counts.values()).items())), all(
            m % 2 == 0 for m in counts.values())
    d = min((d for d in D if n[d] % 2), key=lambda d: (n[d] != 11, sum(map(abs, d)), d))
    axis = next(a for a in [(1,0,0), (0,1,0), (0,0,1)] if any(cross(d, a)))
    b = primitive(cross(d, axis))
    c = primitive(cross(d, b))
    for t in range(67):
        u = primitive(tuple(x+t*y for x, y in zip(b, c)))
        if len({dot(u, p) for p in A}) == n[d]:
            return nh, ("secant", d, "normal", u, "m", n[d])
    raise AssertionError("failed to isolate direction")

I = tuple(range(16))
E = tuple(combinations(I, 2))
local_edges = tuple(combinations(range(12), 2))
orbits = Counter(min(tuple(sorted(i ^ g for i in O)) for g in I)
                 for O in combinations(I, 4))
assert len(orbits) == 140 and sum(orbits.values()) == 1820
print("omission orbit sizes:", dict(Counter(orbits.values())), flush=True)

def run(k):
    V = (1, 2, 3, k)
    P = [tuple((-1 if ((b&t).bit_count() & 1) else 1)*V[t^a]
               for t in range(4)) for a in range(4) for b in range(4)]
    assert len(set(map(primitive, P))) == 16
    F = {q: primitive(dual(*(P[i] for i in q))) for q in combinations(I, 3)}
    # primitive() would already have rejected any collinear triple.
    planes = set(F.values())
    occupancy = Counter(sum(dot(h, p) == 0 for p in P) for h in planes)
    off = {h: next(i for i in I if dot(h, P[i])) for h in planes}
    hits = defaultdict(list)
    for e, f in combinations(E, 2):
        i, j = e
        a, b = f
        if i in f or j in f:
            continue
        h = F[tuple(sorted((i, j, a)))]
        if dot(h, P[b]):
            continue
        # Intersect e with the plane through f and a point outside h.
        g = F[tuple(sorted((a, b, off[h])))]
        r, s = dot(g, P[i]), dot(g, P[j])
        assert r and s
        x = primitive(tuple(s*y-r*z for y, z in zip(P[i], P[j])))
        hits[e].append((f, x))
        hits[f].append((e, x))

    totals, weighted = Counter(), Counter()
    minima = Counter()
    best = None
    for O, mult in sorted(orbits.items()):
        S = tuple(i for i in I if i not in O)
        mates = {e: sorted({x for f, x in hits[e] if f[0] in S and f[1] in S})
                 for e in combinations(S, 2)}
        anchors = []
        for Q in combinations(S, 4):
            if not dot(F[Q[:3]], P[Q[3]]):
                continue
            for o in Q:
                a, b, c = (i for i in Q if i != o)
                es = (edge(o, a), edge(o, b), edge(o, c))
                anchors.append((len(mates[es[0]])*len(mates[es[1]])*len(mates[es[2]]),
                                o, a, b, c))
        assert anchors, ("nonspanning", k, O)
        trials, o, a, b, c = min(anchors)
        stats = Counter(masks=1, anchor_choices=trials, valid=0,
                        all_mated=0, line_even=0, all_even=0)
        coords = [[tuple(P[i][t] for t in range(4) if t != j) for i in S]
                  for j in range(4)]
        low = 67
        seen = set()
        for X in product(*(mates[edge(o, i)] for i in (a, b, c))):
            H = primitive(dual(*X))
            assert H not in seen
            seen.add(H)
            w = tuple(dot(H, P[i]) for i in S)
            if 0 in w:
                continue
            stats["valid"] += 1
            j = next(t for t in range(4) if H[t])
            B = coords[j]
            D = Counter()
            # B[i]/w[i] are the rational affine coordinates. Clear the
            # two denominators before reducing each secant direction.
            for i, l in local_edges:
                x, y, z = B[i]
                X1, Y1, Z1 = B[l]
                r, s = w[i], w[l]
                D[direction(r*X1-s*x, r*Y1-s*y, r*Z1-s*z)] += 1
            singles = sum(r == 1 for r in D.values())
            low = min(low, singles)
            score = (singles, max(map(abs, H)), sum(map(abs, H)), O, H)
            if best is None or score < best[0]:
                best = (score, S, D)
            if singles:
                continue
            stats["all_mated"] += 1
            if any(r % 2 for r in D.values()):
                continue
            stats["line_even"] += 1
            nh, mh, ok = explicit_check(affine(P, S, H), D, True)
            stats["all_even"] += int(ok)
            print("LINE SURVIVOR", k, "omitted", O, "H", H,
                  "n histogram", nh, "exceptional m histogram", mh,
                  "generic m", 12, "ALL EVEN", ok, flush=True)
        assert len(seen) == trials
        minima[low if low != 67 else "no valid chart"] += 1
        totals.update(stats)
        weighted.update({s: mult*v for s, v in stats.items()})
    print("k", k, "spanned plane occupancies", dict(sorted(occupancy.items())),
          "\nrepresentative totals", dict(totals), "\norbit-weighted", dict(weighted),
          "\nminimum singleton counts by mask", dict(minima), flush=True)
    if best:
        (s, _, _, O, H), S, D = best
        A = affine(P, S, H)
        print("best anchor chart: singles", s, "omitted", O, "H", H,
              "direct certificate", explicit_check(A, D, not any(r % 2 for r in D.values())),
              flush=True)

for k in (5, 7, 11):
    run(k)
```
