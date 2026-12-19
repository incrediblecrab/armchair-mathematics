```python
from collections import Counter
from itertools import combinations
from math import comb
from hashlib import sha256
from random import Random
from time import monotonic
import sys
import numpy as np

start = monotonic()
N, U, TARGET = 29, (1 << 29) - 1, 1025
sys.setrecursionlimit(10000)

def points(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, t):
    return ((x << t) & U) | (x >> (N - t))

def compositions(n, k):
    for cuts in combinations(range(1, n), k - 1):
        yield tuple(b - a for a, b in zip((0,) + cuts, cuts + (n,)))

# Scale a qualifying shift to 1, then start the word at a run boundary.
raw = set()
fixed_shift = 0
for k in range(1, 5):
    gaps = list(compositions(19, k))
    for runs in compositions(10, k):
        for g in gaps:
            x = pos = 0
            for a, b in zip(runs, g):
                x |= ((1 << a) - 1) << pos
                pos += a + b
            raw.add(x)
    fixed_shift += N * comb(9, k-1) * comb(18, k-1) // k

reps = []
incidences = 0
for x in sorted(raw):
    if x not in raw:
        continue
    D = list(points(x))
    stab = 0
    for a in range(1, N):
        y = sum(1 << (a*i % N) for i in D)
        starts = y & ~rot(y, 1)
        if starts.bit_count() <= 4:
            for j in points(starts):
                z = rot(y, (-j) % N)
                raw.discard(z)
                stab += z == x
    assert stab and 812 % stab == 0
    orbit = 812 // stab
    overlaps = [(x & rot(x, t)).bit_count() for t in range(1, N)]
    incidences += orbit * sum(v >= 6 for v in overlaps)
    reps.append((x, max(overlaps), orbit))
assert not raw and incidences == 28 * fixed_shift
classes, labeled = Counter(), Counter()
for x, j, orbit in reps:
    classes[j] += 1
    labeled[j] += orbit
print("overlap classes:", sorted(classes.items()), "labeled:", sorted(labeled.items()),
      "fixed-shift count:", fixed_shift, flush=True)

# odd[h] lists the ten-bit vectors having dot product one with h.
ALL = (1 << 1024) - 2
LOW = (1 << 512) - 1
odd = [sum(1 << v for v in range(1024) if (v & h).bit_count() & 1)
       for h in range(1024)]

def pick(pool, width, rng):
    cut = rng.randrange(width)
    tail = pool >> cut
    if tail:
        return cut + (tail & -tail).bit_length() - 1
    return (pool & -pool).bit_length() - 1

def certificate(hosts, through, rng):
    # A provisional lift on 28 coordinates guides the nine-row search.
    # dual[t] contains every nonzero vector orthogonal to its partial host.
    order = list(range(N))
    rng.shuffle(order)
    dual = [ALL] * N
    col = [0] * N
    for i in order[:-1]:
        hs = through[i]
        zs = [dual[t] for t in hs]
        pool = ALL
        for z in zs:
            k = z.bit_count()
            if k == 1:
                pool &= odd[z.bit_length()-1]
            elif k == 3:
                pool &= odd[z.bit_length()-1] | odd[(z & -z).bit_length()-1]
        for _ in range(16):
            if not pool:
                return None
            v = pick(pool, 1024, rng)
            o = odd[v]
            if all(z & o for z in zs):
                break
            pool ^= 1 << v
        else:
            return None
        col[i] = v & 511
        for t, z in zip(hs, zs):
            dual[t] = z & ~o

    i = order[-1]
    pool, projected = ALL, LOW
    for t in through[i]:
        z = dual[t]
        assert z.bit_count() == 1
        h = z.bit_length() - 1
        pool &= odd[h]
        if h < 512:
            projected &= odd[h]
    preferred = (pool | (pool >> 512)) & LOW
    if not projected:
        return None
    col[i] = pick(preferred or projected, 512, rng)

    # Eliminate on each ten-column restriction, carrying the original
    # coordinate mask to recover its unique nonzero relation.
    packed = [(v << N) | (1 << i) for i, v in enumerate(col)]
    equations = []
    for H in hosts:
        piv = [0] * 9
        rel = []
        for i in H:
            v = packed[i]
            while v >> N:
                k = v.bit_length() - N - 1
                if not piv[k]:
                    piv[k] = v
                    break
                v ^= piv[k]
            else:
                rel.append(v)
        if len(rel) != 1:
            return None
        equations.append((rel[0] << 1) | 1)

    piv = [0] * N
    for e in equations:
        while e > 1:
            k = e.bit_length() - 2
            if not piv[k]:
                piv[k] = e
                break
            e ^= piv[k]
        if e == 1:
            return None
    s = 1
    for k, e in enumerate(piv):
        if (s & e).bit_count() & 1:
            s |= 2 << k
    assert all((s & e).bit_count() % 2 == 0 for e in equations)
    rows = [sum(((v >> k) & 1) << i for i, v in enumerate(col)) for k in range(9)]
    rows.append(s >> 1)

    # Independent verification using rows, not the column relations above.
    for H in hosts:
        mask = sum(1 << i for i in H)
        basis = {}
        for row in rows:
            v = row & mask
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            assert v
            basis[v.bit_length()] = v
    return rows

class SearchBudget(Exception):
    pass

def compatibility(x):
    base = [0]
    for i in points(x):
        base += [v | (1 << i) for v in base]
    base = np.array(base, dtype=np.uint32)
    t = np.arange(N, dtype=np.uint32)[:, None]
    words = (((base << t) & U) | (base >> (N-t))).ravel()
    assert len(words) == 29 * 1024
    X, inv = np.unique(words, return_inverse=True)
    M = np.zeros(len(X), dtype=np.uint32)
    np.bitwise_or.at(M, inv, np.repeat((np.uint32(1) << t).ravel(), 1024))
    vals, counts = np.unique(M, return_counts=True)
    wt = {int(m): int(c) for m, c in zip(vals, counts) if int(m).bit_count() >= 3}
    nodes = 0

    def search(P, need):
        nonlocal nodes
        nodes += 1
        if nodes > 3000 or monotonic()-start > 268:
            raise SearchBudget
        if need <= 0:
            return []
        if sum(wt[m] for m in P) < need:
            return None
        # A clique uses at most one mask from each pairwise-disjoint group.
        groups, unions, maxima = [], [], []
        for m in P:  # decreasing weight, so the first weight is the maximum
            for j, u in enumerate(unions):
                if not (u & m):
                    unions[j] |= m
                    groups[j].append(m)
                    break
            else:
                groups.append([m])
                unions.append(m)
                maxima.append(wt[m])
        bound = sum(maxima)
        if bound < need:
            return None
        if all(len(g) == 1 for g in groups):
            # Singleton groups alone do not prove compatibility: check it.
            if all(a & b for i, a in enumerate(P) for b in P[:i]):
                return P
        j = max(range(len(groups)), key=lambda j: len(groups[j]))
        g = groups[j]
        omit = set(g)
        rest = [m for m in P if m not in omit]
        for a in g:
            if wt[a] + bound - maxima[j] >= need:
                W = search([m for m in rest if m & a], need-wt[a])
                if W is not None:
                    return [a] + W
        if bound - maxima[j] >= need:
            return search(rest, need)
        return None

    for r in sorted({m.bit_count() for m in wt}):
        P = sorted((m for m in wt if m.bit_count() >= r), key=lambda m: (-wt[m], m))
        # Anchor at a minimum-cardinality mask. Its r hosts must cover
        # the clique; every host has the same eligible omission count.
        if r * sum(wt[m] for m in P if m & 1) < TARGET:
            continue
        seen = set()
        for a in P:
            if not (a & 1) or a.bit_count() != r or a in seen:
                continue
            seen.update(rot(a, t) for t in range(N))
            W = search([m for m in P if m != a and m & a], TARGET-wt[a])
            if W is None:
                continue
            W = set(W + [a])
            F = {int(y): int(m) for y, m in zip(X, M) if int(m) in W}
            assert len(F) == sum(wt[m] for m in W) >= TARGET
            gens = []
            for y in sorted(F, key=lambda y: (-y.bit_count(), y)):
                if not any((y & g) == y for g in gens):
                    gens.append(y)
            closure = set()
            for g in gens:
                y = g
                while True:
                    closure.add(y)
                    if not y:
                        break
                    y = (y-1) & g
            B = U ^ x
            print("WIN n=29 B=", list(points(B)), "maximal omissions=",
                  [list(points(g)) for g in gens], "distinct closure=", len(closure))
            for i, g in enumerate(gens):
                witnesses = []
                for h in gens[i:]:
                    both = F[g] & F[h]
                    assert both
                    t = (both & -both).bit_length()-1
                    assert not ((g | h) & rot(B, t))
                    witnesses.append(t)
                print("witnesses for generator", i, "vs indices >= it:", witnesses)
            assert len(closure) >= TARGET
            return True, nodes
    return False, nodes

ranked, capped, attempts = Counter(), Counter(), Counter()
deferred, example = [], None
digest = sha256()
nodes_total = processed = 0
for idx, (x, j, orbit) in enumerate(reps):
    if monotonic()-start > 265:
        break
    D = list(points(x))
    hosts = [[(i+t) % N for i in D] for t in range(N)]
    through = [[(i-d) % N for d in D] for i in range(N)]
    rng = Random(x)
    rows = None
    for trial in range(1, 13):
        rows = certificate(hosts, through, rng)
        if rows is not None:
            break
    if rows is None:
        try:
            win, nodes = compatibility(x)
            nodes_total += nodes
            if win:
                break
            capped[j] += 1
        except SearchBudget:
            for trial in range(13, 109):
                if monotonic()-start > 268:
                    break
                rows = certificate(hosts, through, rng)
                if rows is not None:
                    break
            if rows is None:
                deferred.append(x)
    if rows is not None:
        ranked[j] += 1
        attempts[trial] += 1
        digest.update(b"".join(v.to_bytes(4, "little") for v in [x]+rows))
        if example is None or trial > example[0]:
            example = (trial, D, rows)
    processed += 1

print("processed:", processed, "/", len(reps), "rank-certified:", sorted(ranked.items()),
      "compatibility-capped:", sorted(capped.items()), "deferred masks:", deferred)
print("verified translate ranks:", 29*sum(ranked.values()), "rank trials:", sorted(attempts.items()),
      "completed compatibility search nodes:", nodes_total)
print("certificate SHA256:", digest.hexdigest(), "example (trial,D,ten row masks):", example)
print("first unprocessed index:", processed, "elapsed seconds:", round(monotonic()-start, 2))
```
