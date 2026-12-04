```python
from collections import Counter
from itertools import combinations, pairwise
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N, B, budget = 34, 12, 3
V = range(N)
edges = list(combinations(V, 2))
short = {e for e in edges if e[1] - e[0] <= 2}
vid = {e: k for k, e in enumerate(edges, 1)}
lt = [(1 << v) - 1 for v in V]
gt = [((1 << N) - 1) ^ ((1 << (v + 1)) - 1) for v in V]
R = [0] * N

def toggle(u, v):
    R[u] ^= 1 << v
    R[v] ^= 1 << u

for e in short:
    toggle(*e)

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def first(mask):
    assert mask
    return (mask & -mask).bit_length() - 1

def red_path(chords):
    # The outer edge must have span >= 3, hence be a permanent chord.
    for i, l in chords:
        inside = gt[i] & lt[l]
        for j in bits(R[l] & inside):
            ks = R[j] & gt[j] & inside
            if ks:
                return (i, l, j, first(ks))
        for k in bits(R[i] & inside):
            js = R[k] & lt[k] & inside
            if js:
                return (l, i, k, first(js))
    return None

def blue_cycle():
    for s in range(N - B + 1):
        layer = [1 << s]
        for _ in range(B - 1):
            f = layer[-1]
            if not f:
                break
            m = first(f)
            # All successors exceed m. Those not reached directly from m
            # need only be tested against the other members of this layer.
            missing = gt[m] & R[m]
            nxt = gt[m] ^ missing
            for v in bits(missing):
                if f & lt[v] & ~R[v]:
                    nxt |= 1 << v
            layer.append(nxt)
        if len(layer) == B and (ends := layer[-1] & ~R[s]):
            v = first(ends)
            p = [v]
            for f in reversed(layer[:-1]):
                v = first(f & lt[v] & ~R[v])
                p.append(v)
            return tuple(reversed(p))
    return None

def independent_counts(red):
    fwd = rev = cycles = 0
    for i, j, k, l in combinations(V, 4):
        if (i, l) in red and (j, k) in red:
            fwd += (j, l) in red
            rev += (i, k) in red
    for s in range(N - B + 1):
        ways = [int(v == s) for v in V]
        for _ in range(B - 1):
            ways = [sum(ways[u] for u in range(s, v) if (u, v) not in red)
                    for v in V]
        cycles += sum(ways[v] for v in range(s + 1, N) if (s, v) not in red)
    return fwd, rev, cycles

def ep(u, v):
    return (u, v) if u < v else (v, u)

def cycle_edges(p):
    return tuple(pairwise(p)) + ((p[0], p[-1]),)

def mirror(e):
    u, v = e
    return (N - 1 - v, N - 1 - u)

root = blue_cycle()
base_counts = independent_counts(short)
assert root == tuple(range(0, 34, 3)) and base_counts == (0, 0, 1)
moves = cycle_edges(root)
reps = [e for e in moves if e <= mirror(e)]
assert len(moves) == 12 and len(reps) == 7
print("baseline", base_counts, "cycle", root, "first moves", moves, flush=True)

paths, cycles = set(), {root}

def search(chords, deleted, seen, stats):
    key = (chords, deleted)
    if key in seen:
        stats["revisited"] += 1
        return None
    seen.add(key)
    p = red_path(chords)
    if p is not None:
        paths.add(p)
        opts = [ep(u, v) for u, v in pairwise(p) if abs(u - v) <= 2]
        stats["red branch" if opts else "permanent red path"] += 1
        for e in opts:
            toggle(*e)
            ans = search(chords, deleted | (1 << vid[e]), seen, stats)
            toggle(*e)
            if ans is not None:
                return ans
        return None
    c = blue_cycle()
    if c is None:
        stats["avoiding"] += 1
        return {e for e in edges if R[e[0]] & (1 << e[1])}
    cycles.add(c)
    if len(chords) == budget:
        stats["blue cycle at budget"] += 1
        return None
    opts = [e for e in cycle_edges(c) if e not in short]
    stats["blue branch" if opts else "permanent blue cycle"] += 1
    for e in opts:
        toggle(*e)
        ans = search(tuple(sorted(chords + (e,))), deleted, seen, stats)
        toggle(*e)
        if ans is not None:
            return ans
    return None

total = Counter()
for e in reps:
    seen, stats = set(), Counter()
    toggle(*e)
    ans = search((e,), 0, seen, stats)
    toggle(*e)
    print("first chord", e, "distinct states", len(seen), dict(stats), flush=True)
    total.update(stats)
    if ans is not None:
        counts = independent_counts(ans)
        assert counts == (0, 0, 0) and len(ans - short) <= budget
        print("WITNESS: start red exactly at spans 1 and 2;",
              "add", sorted(ans - short), "delete", sorted(short - ans),
              "independent counts", counts, flush=True)
        break
else:
    # Independently recheck exhaustion: use only obstructions actually
    # found, their mirrors, and the budget. Red is Boolean true.
    clauses = set()
    def record(es, sign):
        for orbit_member in (es, tuple(map(mirror, es))):
            clauses.add(tuple(sorted(sign * vid[e] for e in orbit_member)))

    for p in paths:
        ranks = tuple(sorted(p).index(v) for v in p)
        assert ranks in ((0, 3, 1, 2), (3, 0, 2, 1))
        record(tuple(ep(u, v) for u, v in pairwise(p)), -1)
    for c in cycles:
        assert len(c) == len(set(c)) == B and c == tuple(sorted(c))
        record(cycle_edges(c), 1)
    ordered = sorted(clauses)
    cap = CardEnc.atmost(lits=[vid[e] for e in edges if e not in short],
                         bound=budget, top_id=len(edges), encoding=EncType.seqcounter)
    with Solver(name="g4", bootstrap_with=ordered + cap.clauses) as solver:
        sat = solver.solve()
        assert not sat
    digest = sha256("".join(" ".join(map(str, c)) + " 0\n"
                            for c in ordered).encode()).hexdigest()
    print("EXHAUSTED; branch totals excluding root:", dict(total))
    print("Independent SAT check: UNSAT;",
          sum(c[0] < 0 for c in ordered), "red-path clauses;",
          sum(c[0] > 0 for c in ordered), "blue-cycle clauses;",
          len(cap.clauses), "budget clauses; obstruction SHA-256", digest)
```
