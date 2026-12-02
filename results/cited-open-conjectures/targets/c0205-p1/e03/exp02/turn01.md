```python
from collections import Counter, deque
from itertools import combinations
from random import Random

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def cuts(n, k):
    return [sum(1 << v for v in s)
            for j in range(k + 1) for s in combinations(range(n), j)]

def transpose(a):
    t = [0] * len(a)
    for u, row in enumerate(a):
        for v in bits(row):
            t[v] |= 1 << u
    return t

def reach(a, root, alive):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = a[b.bit_length() - 1] & alive & ~seen
        seen |= new
        todo |= new
    return seen

def strong(a, t, s):
    alive = ((1 << len(a)) - 1) ^ s
    r = (alive & -alive).bit_length() - 1
    return reach(a, r, alive) == alive and reach(t, r, alive) == alive

n, z = 11, 11
full = (1 << n) - 1
s1, s2, d2 = cuts(n, 1), cuts(n, 2), cuts(n + 1, 2)
arcs = [(u, v) for u in range(n) for v in range(n)
        if u != v and not (u < 4 and 4 <= v < 9)]
start = [sum(1 << v for x, v in arcs if x == u) for u in range(n)]

def last_three(seed):
    a = start.copy()
    t = transpose(a)
    order = arcs.copy()
    Random(seed).shuffle(order)
    history = deque([tuple(a)], maxlen=3)
    for u, v in order:
        a[u] ^= 1 << v
        t[v] ^= 1 << u
        if (min(a[u].bit_count(), t[v].bit_count()) >= 2
            and all((a[w].bit_count(), t[w].bit_count()) != (2, 2)
                    for w in (u, v))
            and all(strong(a, t, s) for s in s1)):
            history.append(tuple(a))
        else:
            a[u] ^= 1 << v
            t[v] ^= 1 << u
    assert len(history) == 3
    return tuple(reversed(history))  # offset 0 is the terminal state

def families(a, t):
    sources, sinks = {}, {}
    for s in s2:
        left = alive = full ^ s
        while left:
            r = (left & -left).bit_length() - 1
            f, b = reach(a, r, alive), reach(t, r, alive)
            c = f & b
            left &= ~c
            if c == b:
                sources.setdefault(c, s)
            if c == f:
                sinks.setdefault(c, s)
    return sources, sinks

def min_edges(family):
    edges = []
    for c in sorted(family, key=lambda x: (x.bit_count(), x)):
        if not any((d & c) == d for d in edges):
            edges.append(c)
    return edges

def witness(a, u, v, separators):
    # The unmodified graph is strong after every listed deletion. It therefore
    # suffices to test whether the removed arc still has a replacement path.
    g = list(a)
    g[u] ^= 1 << v
    endpoints = (1 << u) | (1 << v)
    allv = (1 << len(g)) - 1
    for s in separators:
        if not s & endpoints:
            r = reach(g, u, allv ^ s)
            if not r & (1 << v):
                return s, r
    return None

tot = Counter()
forced_hist, low_in_hist, bad_hist, deficit_hist = (Counter() for _ in range(4))
offset_stats = [Counter() for _ in range(3)]
seen, best, closest = set(), None, None
three = [m for m in range(1 << n) if m.bit_count() == 3]

for seed in range(64):
    for offset, h in enumerate(last_three(seed)):
        assert h not in seen or isinstance(h, tuple)
        seen.add(h)
        stats = offset_stats[offset]
        tot["states"] += 1
        t = transpose(h)
        assert all(strong(h, t, s) for s in s1)
        out = [x.bit_count() for x in h]
        ind = [x.bit_count() for x in t]
        assert all(min(o, i) >= 2 and (o, i) != (2, 2) for o, i in zip(out, ind))
        # An outdegree-two vertex must receive an outgoing spoke to z.
        # If its old indegree is three, it must also receive a spoke from z.
        forced = sum(1 << v for v in range(n)
                     if ind[v] == 2 or (out[v] == 2 and ind[v] == 3))
        forced_hist[forced.bit_count()] += 1
        low_in_hist[ind.count(2)] += 1

        src, sink = families(h, t)
        se, te = min_edges(src), min_edges(sink)
        ps = [p for p in three if all(c & p for c in se)]
        qs = []
        for q in range(1 << n):
            if q.bit_count() < 4 or not all(c & q for c in te):
                continue
            private = 0
            for c in te:
                x = c & q
                if x.bit_count() == 1:
                    private |= x
            if private == q:
                qs.append(q)

        tot["states_with_P"] += bool(ps)
        tot["states_with_Q"] += bool(qs)
        tot["states_with_pairs"] += bool(ps and qs)
        tot["states_with_degree_forced_P"] += any((p & forced) == forced for p in ps)
        stats["source_sink_pairs"] += len(ps) * len(qs)
        inherited = None
        state_valid = False
        for p in ps:
            for q in qs:
                bad = tuple(v for v in range(n) if
                            ind[v] + ((p >> v) & 1) == 3
                            and out[v] + ((q >> v) & 1) == 3)
                bad_hist[len(bad)] += 1
                if closest is None or len(bad) < closest[0]:
                    closest = (len(bad), seed, offset, h, p, q, bad)
                if bad:
                    continue
                state_valid = True
                stats["degree_valid_pairs"] += 1
                d = tuple(row | (((q >> v) & 1) << z) for v, row in enumerate(h)) + (p,)
                dt = transpose(d)
                assert all(strong(d, dt, s) for s in d2)
                if inherited is None:
                    inherited = {(u, v): witness(h, u, v, s1)
                                 for u, row in enumerate(h) for v in bits(row)}

                aw = {}
                removable = []
                for (u, v), w in inherited.items():
                    if w is not None:
                        aw[u, v] = (w[0] | (1 << z), w[1])
                    else:
                        w = witness(d, u, v, d2)
                        if w is None:
                            removable.append((u, v))
                        else:
                            aw[u, v] = w
                for v in bits(p):
                    aw[z, v] = (p ^ (1 << v), 1 << z)
                for u in bits(q):
                    c = next(c for c in te if (c & q) == 1 << u)
                    aw[u, z] = (sink[c], c)

                deficit = len(removable)
                deficit_hist[deficit] += 1
                if best is None or deficit < best[0]:
                    best = (deficit, seed, offset, h, p, q, d,
                            sum(w is not None for w in inherited.values()),
                            tuple(removable), aw)
        stats["degree_valid_states"] += state_valid

print("Orders: Random(seed).shuffle(lexicographic arcs), seeds 0..63;"
      " forbidden 0..3 -> 4..8; separators 9,10; z=11.")
print("State occurrences:", dict(tot), "distinct labeled states:", len(seen))
print("By offset from terminal:", [dict(c) for c in offset_stats])
print("Old indegree-two count : states", sorted(low_in_hist.items()))
print("Forced P size for degree validity : states", sorted(forced_hist.items()))
print("Number of (3,3) vertices : source/sink-valid completions", sorted(bad_hist.items()))
print("Number of removable old arcs : degree-valid completions", sorted(deficit_hist.items()))
print("Closest by degree (bad count, seed, offset, H masks, P mask, Q mask, bad vertices):", closest)
if best is None:
    print("Minimum removable count undefined: no degree-valid completion.")
else:
    deficit, seed, offset, h, p, q, d, ni, rem, aw = best
    print("Best: deficit, seed, offset, H, P, Q, D:", deficit, seed, offset, h, p, q, d)
    print("Degrees (out,in):", list(zip(map(int.bit_count, d), map(int.bit_count, transpose(d)))))
    print("Inherited critical old arcs:", ni, "removable old arcs:", rem)
    # Verify every sole-crossing certificate, including the private sink witnesses.
    for (u, v), (s, x) in aw.items():
        y = ((1 << len(d)) - 1) & ~(s | x)
        assert s.bit_count() <= 2 and not s & x and x >> u & 1 and y >> v & 1
        assert [(a, b) for a in bits(x) for b in bits(d[a] & y)] == [(u, v)]
    assert len(aw) + deficit == sum(row.bit_count() for row in d)
    if deficit == 0:
        dt = transpose(d)
        print("Deletion checks (deleted mask, forward mask, reverse mask from least survivor):")
        for s in d2:
            alive = ((1 << len(d)) - 1) ^ s
            r = (alive & -alive).bit_length() - 1
            print((s, reach(d, r, alive), reach(dt, r, alive)))
        print("Individual witnesses (tail, head, deleted mask, sole-exit side mask):")
        print([(*e, *aw[e]) for e in sorted(aw)])
```
