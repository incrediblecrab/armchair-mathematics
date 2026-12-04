```python
from itertools import permutations, combinations_with_replacement
from collections import Counter
import json, tempfile

# Enumerate the incidence data a completed sweep would have to realize.
# Each profile is (parallel classes, finite same-color crossing blocks).
N = 5
bc = int.bit_count
bits = range(1, 32)
perms = list(permutations(range(N)))
maps = {
    p: tuple(sum(1 << p[i] for i in range(N) if s >> i & 1)
             for s in range(32))
    for p in perms
}
edges = [s for s in bits if bc(s) == 2]
edge_mask = {s: sum(1 << j for j, e in enumerate(edges) if e & s == e)
             for s in bits}

def setparts(s):
    if not s:
        yield ()
        return
    a = s & -s
    b = s
    while b:
        if b & a:
            for t in setparts(s ^ b):
                yield (b,) + t
        b = (b - 1) & s

def transform(profile, mp):
    return tuple(tuple(sorted(mp[s] for s in blocks)) for blocks in profile)

def profiles():
    out = set()
    seen_sizes = set()
    for dirs in setparts(31):
        sizes = tuple(sorted(map(bc, dirs)))
        if sizes in seen_sizes:
            continue
        seen_sizes.add(sizes)
        remaining = (1 << len(edges)) - 1
        for d in dirs:
            remaining &= ~edge_mask[d]
        choices = [s for s in bits if bc(s) >= 2
                   and edge_mask[s] & remaining == edge_mask[s]]

        def finish(rem, vertices):
            if rem:
                pivot = rem & -rem
                for s in choices:
                    es = edge_mask[s]
                    if es & pivot and es & rem == es:
                        finish(rem ^ es, vertices + (s,))
                return
            # Five opposite-color lines must each carry a vertex.
            # A line's own witness uses at least two of its five cross-color
            # incidences, leaving at most three for its same-color vertices.
            if len(vertices) < 5 or sum(map(bc, vertices)) > 15:
                return
            if any(sum(s >> i & 1 for s in vertices) > 3 for i in range(N)):
                return
            out.add(min(transform((dirs, vertices), mp) for mp in maps.values()))
        finish(remaining, ())
    return sorted(out)

def autos(P):
    _, v = P
    return [(p, tuple(sorted(range(len(v)), key=lambda j: mp[v[j]])))
            for p, mp in maps.items() if transform(P, mp) == P]

def move(x, src, dst):
    return tuple(dst[0][x[i]] for i in src[1])

def placements(P, Q, forbidden=(0,)*5):
    # Assign every finite P vertex to exactly one Q line, and every Q line
    # at least one P vertex. A cell of the 5-by-5 incidence board is a
    # red-blue pair; it cannot be consumed twice.
    v = P[1]
    cap = [5 - sum(s >> j & 1 for s in Q[1]) for j in range(5)]
    occupied = [0]*5
    def rec(k, used, x):
        if 5 - bc(used) > len(v) - k:
            return
        if k == len(v):
            yield x
            return
        s = v[k]
        for j in range(5):
            old = occupied[j]
            if s & (old | forbidden[j]) or bc(old | s) > cap[j]:
                continue
            occupied[j] = old | s
            yield from rec(k+1, used | (1 << j), x+(j,))
            occupied[j] = old
    yield from rec(0, 0, ())

def projective_flats(P, Q, x, y):
    h = 1 << 10
    flats = ([h | d for d in P[0]] + [h | (d << 5) for d in Q[0]]
             + [s | (1 << (5+j)) for s,j in zip(P[1],x)]
             + [(s << 5) | (1 << i) for s,i in zip(Q[1],y)])
    for i in range(5):
        for j in range(5,10):
            pair = (1 << i) | (1 << j)
            if not any(f & pair == pair for f in flats):
                flats.append(pair)
    assert sum(bc(f)*(bc(f)-1)//2 for f in flats) == 55
    return tuple(sorted(flats))

def melchior(flats, subset):
    # For a nonpencil projective subarrangement, sum_{k>=2}(3-k)t_k >= 3.
    n = bc(subset)
    score = 0
    for f in flats:
        k = bc(f & subset)
        if k == n:
            return True
        if k >= 2:
            score += 3-k
    return score >= 3

Ps = profiles()
print("One-color profiles (indices; masks use bits 0..4):")
for i,p in enumerate(Ps):
    print(i, p)
As = [autos(p) for p in Ps]
full = 2047
subsets = sorted((s for s in range(1, full+1) if bc(s) >= 4),
                 key=bc, reverse=True)
kept = []
totals = Counter()
for a,b in combinations_with_replacement(range(len(Ps)),2):
    P,Q = Ps[a],Ps[b]
    ordinary = 25 - sum(map(bc,P[1]+Q[1]))
    if ordinary < 0:
        continue
    score = ordinary + sum(2-bc(s) for s in P[0]+Q[0]+P[1]+Q[1])
    if score < 3:
        continue
    totals["profile_pairs_after_full_board_and_Melchior_bounds"] += 1
    actions = [(u,v) for u in As[a] for v in As[b]]
    seen_x = set()
    complete = good = 0
    for x in placements(P,Q):
        if x in seen_x:
            continue
        stabilizer = []
        for u,v in actions:
            image = move(x,u,v)
            seen_x.add(image)
            if image == x:
                stabilizer.append((u,v))
        forbidden = tuple(sum(1 << j for s,j in zip(P[1],x) if s >> i & 1)
                          for i in range(5))
        seen_y = set()
        for y in placements(Q,P,forbidden):
            if y in seen_y:
                continue
            seen_y.update(move(y,v,u) for u,v in stabilizer)
            complete += 1
            F = projective_flats(P,Q,x,y)
            assert melchior(F,full)
            if all(melchior(F,s) for s in subsets):
                good += 1
                kept.append((a,b,F))
    totals["completed_incidence_orbits"] += complete
    totals["pass_all_subarrangement_Melchior"] += good
    print("profile pair", (a,b), "ordinary affine RB points", ordinary,
          "completed orbits", complete, "pass all restrictions", good)
print("Totals (no color exchange within equal profile pairs):", dict(totals))
for item in kept[:30]:
    print("surviving projective flat masks", item)
if kept:
    with tempfile.NamedTemporaryFile(mode="w", prefix="nice55_incidence_",
                                     suffix=".json", delete=False) as f:
        json.dump(kept, f)
        print("Full sweep input:", f.name)
```
