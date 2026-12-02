```python
from collections import Counter
from itertools import combinations
from random import Random
from hashlib import sha256
from struct import pack

seed = (394, 457, 56, 387, 97, 22, 52, 84, 100)
U = tuple(range(7, 15))
FULL = (1 << 15) - 1
UMASK = sum(1 << u for u in U)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def transpose(g):
    r = [0] * len(g)
    for u, row in enumerate(g):
        for v in bits(row):
            r[v] |= 1 << u
    return r

def lives(n):
    full = (1 << n) - 1
    return tuple(full ^ sum(1 << v for v in S)
                 for d in range(3) for S in combinations(range(n), d))

def reach(g, start_bit, live):
    seen = todo = start_bit
    while todo and seen != live:
        b = todo & -todo
        new = g[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def strong(g, r, live):
    b = live & -live
    return reach(g, b, live) == live and reach(r, b, live) == live

def separator(g, u, v, test_lives):
    assert g[u] & (1 << v)
    h = list(g)
    h[u] ^= 1 << v
    ends = (1 << u) | (1 << v)
    for live in test_lives:
        if live & ends == ends and not reach(h, 1 << u, live) & (1 << v):
            return tuple(bits(((1 << len(g)) - 1) ^ live))
    return None

seed_arcs = tuple((u, v) for u, row in enumerate(seed) for v in bits(row))
L9, L15 = lives(9), lives(15)
r9 = transpose(seed)
assert len(L9) == 46 and len(L15) == 121 and len(seed_arcs) == 31
assert all(strong(seed, r9, L) for L in L9)
assert all(separator(seed, u, v, L9) is not None for u, v in seed_arcs)

def routing(rng):
    left = list(seed_arcs)
    g = list(seed) + [0] * 6
    triples = []
    for w in range(9, 15):
        while True:
            t = rng.sample(left, 3)
            if len({u for u, v in t}) == len({v for u, v in t}) == 3:
                break
        for u, v in t:
            left.remove((u, v))
            g[u] ^= 1 << v
            g[u] |= 1 << w
            g[w] |= 1 << v
        triples.append(tuple(sorted(t)))
    return tuple(g), tuple(triples)

def matchings(V):
    if not V:
        yield ()
        return
    u = V[0]
    for i, v in enumerate(V[1:], 1):
        for tail in matchings(V[1:i] + V[i+1:]):
            yield ((u, v),) + tail
            yield ((v, u),) + tail

def arcbit(u, v):
    return 1 << (8 * (u - 7) + v - 7)

patterns = [(sum(arcbit(u, v) for u, v in p), p) for p in matchings(U)]
assert len(patterns) == len({m for m, p in patterns}) == 105 * 16

total, packing_hist, critical_hist, removable_hist = (Counter() for _ in range(4))
failure_hist = Counter()
seen = set()
digest = sha256()
screen_example = completion_example = None
screen_score = completion_score = (-1, -1000)
hit = None

for batch in range(8):
    rng = Random(6914700 + batch)
    c = Counter()
    while c["routes"] < 1024:
        g, triples = routing(rng)
        if g in seen:
            continue
        seen.add(g)
        digest.update(pack("<15H", *g))
        c["routes"] += 1
        r = transpose(g)
        assert tuple(u for u in range(15) if
                     g[u].bit_count() == r[u].bit_count() == 3) == U
        bad = tuple(L for L in L15 if not strong(g, r, L))
        failure_hist[len(bad)] += 1
        if not bad:
            c["already_strong"] += 1
            continue
        c["failed_routes"] += 1
        assert all((FULL ^ L) >> 9 for L in bad)

        # By Menger, a missing u->v lacks three independent bypasses
        # exactly when some deletion set avoiding u,v makes v unreachable.
        # Only failed deletion sets can do this.
        allowed = 0
        for L in bad:
            for u in bits(L & UMASK):
                missed = L & UMASK & ~reach(g, 1 << u, L)
                allowed |= (missed >> 7) << (8 * (u - 7))
        existing = sum((g[u] >> 7) << (8 * (u - 7)) for u in U)
        assert not existing & allowed

        size = 0
        survivors = []
        for mask, p in patterns:
            size = max(size, (mask & allowed).bit_count())
            if mask & existing:
                continue
            c["duplicate_free"] += 1
            if mask & allowed == mask:
                survivors.append(p)
        packing_hist[size] += 1
        c["bypass_survivors"] += len(survivors)
        c["routes_with_bypass_survivors"] += bool(survivors)
        score = (size, len(survivors))
        if score > screen_score:
            screen_score = score
            screen_example = dict(triples=triples, failed_sets=len(bad),
                                  max_disjoint_repairs=size, patterns=len(survivors),
                                  viable_arcs=[(u, v) for u in U for v in U
                                               if arcbit(u, v) & allowed])

        for p in survivors:
            h = list(g)
            for u, v in p:
                h[u] |= 1 << v
            hr = transpose(h)
            if not all(strong(h, hr, L) for L in bad):
                continue
            assert all(strong(h, hr, L) for L in L15)
            assert all((h[u].bit_count(), hr[u].bit_count()) != (3, 3)
                       for u in range(15))
            c["restored_after_filter"] += 1
            repair_seps = {(u, v): separator(h, u, v, bad) for u, v in p}
            ncrit = sum(S is not None for S in repair_seps.values())
            critical_hist[ncrit] += 1
            removable = []
            heavy_seps = {}
            if ncrit == 4:
                c["four_critical"] += 1
                for u, row in enumerate(h):
                    for v in bits(row):
                        if row.bit_count() > 3 and hr[v].bit_count() > 3:
                            S = separator(h, u, v, L15)
                            if S is None:
                                removable.append((u, v))
                            else:
                                heavy_seps[u, v] = S
                removable_hist[len(removable)] += 1
            score = (ncrit, -len(removable))
            if score > completion_score:
                completion_score = score
                completion_example = dict(triples=triples, repairs=p, masks=h,
                                          repair_separators=repair_seps)
                if ncrit == 4:
                    completion_example.update(removable=removable,
                                              heavy_separators=heavy_seps)
            if ncrit == 4 and not removable:
                cert = {(u, v): separator(h, u, v, L15)
                        for u, row in enumerate(h) for v in bits(row)}
                assert all(S is not None for S in cert.values())
                hit = dict(triples=triples, repairs=p, masks=h, all_arc_separators=cert)
                break
        if hit:
            break
    total.update(c)
    print("batch", batch, dict(c), flush=True)
    if hit:
        break

print("seed: 46/46 deletion tests, 31/31 critical arcs")
print("totals", dict(total), "routing-mask SHA256", digest.hexdigest())
print("failed deletion sets per route:", sorted(failure_hist.items()))
print("maximum disjoint viable repairs on failed routes:", sorted(packing_hist.items()))
print("critical repairs among restored filter survivors:", sorted(critical_hist.items()))
print("removable nonrepair arcs when all four repairs critical:", sorted(removable_hist.items()))
print("best bypass screen:", screen_example)
print("best restored filter survivor:", completion_example)
print("counterexample:", hit)
```
