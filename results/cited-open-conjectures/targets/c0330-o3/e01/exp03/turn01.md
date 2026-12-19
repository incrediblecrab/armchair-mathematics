```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import time

# First pass: all non-universal-A incidence patterns for s=4, all hub
# graphs, and all twin types. Each bit of a truth table is one hub graph.
start = time.monotonic()
pairs = list(combinations(range(6), 2))
N = 1 << 15
ALL = (1 << N) - 1
V = range(6)
edge = {}
for j, (b, c) in enumerate(pairs):
    z = 1 << j
    edge[b, c] = edge[c, b] = (ALL // ((1 << z) + 1)) << z
Q = [ALL] * 64
ids = [[i for i in V if x >> i & 1] for x in range(64)]
for x in range(64):
    for b, c in combinations(ids[x], 2):
        Q[x] &= edge[b, c]
types = [x for x in range(1, 64) if x.bit_count() <= 2]
subs = [[y for y in range(64) if not y & ~x] for x in range(64)]
no_b = [subs[63 ^ (1 << b)] for b in V]
omega2 = {(b,c): [(x, Q[x | (1 << b)] & Q[x | (1 << c)])
                    for x in subs[63 ^ (1 << b) ^ (1 << c)]]
          for b,c in pairs}
cost = []
for k in range(16):
    raw = bytearray(N // 8)
    for i in range(N):
        if i.bit_count() <= k:
            raw[i >> 3] |= 1 << (i & 7)
    cost.append(int.from_bytes(raw, "little"))
maps = [[sum(1 << p[i] for i in range(4) if x >> i & 1) for x in range(16)]
        for p in permutations(range(4))]

seen = set()
counts = Counter()
by_e = Counter()
by_D = Counter()
examples = []
hub_graphs = set()
k24 = sum(1 << j for j,(b,c) in enumerate(pairs) if (b < 2) != (c < 2))
def is_k24(g):
    ns = [0]*6
    for j,(b,c) in enumerate(pairs):
        if g >> j & 1:
            ns[b] |= 1 << c
            ns[c] |= 1 << b
    return (sorted(x.bit_count() for x in ns) == [2,2,2,2,4,4]
            and all(ns[b] == (63 ^ ns[c]) for b,c in pairs if ns[b] >> c & 1))

for M in combinations_with_replacement(range(16), 6):
    if M in seen:
        continue
    seen.update(tuple(sorted(p[x] for x in M)) for p in maps)
    U = [0]*64
    for x in range(1,64):
        U[x] = U[x & (x-1)] | M[(x & -x).bit_length()-1]
    if U[63] != 15:
        continue  # An A vertex would be universal; Prop. 2.4 and Thm. 1.2 apply.
    counts["incidence_orbits"] += 1
    D = sum(x.bit_count() for x in M)
    feas = {}
    singles = doubles = 0
    for t in types:
        f = ALL
        for b in ids[63 ^ t]:
            if M[b]:
                w = 0
                for x in subs[t]:
                    if (M[b] | U[x]).bit_count() <= len(ids[x]):
                        w |= Q[x | (1 << b)]
                f &= w
                if not f:
                    break
        if f:
            feas[t] = f
            if len(ids[t]) == 1:
                singles |= f
            else:
                doubles |= f
    ok = (singles & cost[min(15,D+4)]) | (doubles & cost[min(15,D)])
    if not ok:
        continue
    counts["incidence_orbits_with_feasible_twins_and_budget"] += 1
    # Hub-hub nonedge: a witness using a twin forces T={b,c} and
    # then no other hub can be in that witness.
    for b,c in pairs:
        u = M[b] | M[c]
        if not u:
            continue
        w = edge[b,c]
        if u.bit_count() <= 1:
            w |= feas.get((1<<b) | (1<<c),0)
        for x,q in omega2[b,c]:
            if (u | U[x]).bit_count() <= len(ids[x]):
                w |= q
        ok &= w
        if not ok:
            break
    if not ok:
        continue
    # A-hub nonedge: with a twin, at most one further hub is possible.
    for b in V:
        for a in range(4):
            bit = 1 << a
            if not M[b] & bit:
                continue
            w = 0
            for x in no_b[b]:
                if not U[x] & bit and (M[b] | U[x]).bit_count() <= len(ids[x]):
                    w |= Q[x | (1 << b)]
            for t,f in feas.items():
                if not t >> b & 1:
                    continue
                for x in subs[t ^ (1 << b)]:
                    if not U[x] & bit and (M[b] | U[x]).bit_count() <= 1 + len(ids[x]):
                        w |= f & Q[x | (1 << b)]
            ok &= w
            if not ok:
                break
        if not ok:
            break
    if not ok:
        continue
    counts["surviving_incidence_orbits"] += 1
    # Use bytes to avoid repeatedly shifting a 32768-bit integer.
    for jj,v in enumerate(ok.to_bytes(N//8,"little")):
        while v:
            bit = v & -v
            v ^= bit
            g = 8*jj + bit.bit_length()-1
            by_D[D] += 1
            by_e[g.bit_count()] += 1
            hub_graphs.add(g)
            if len(examples) < 10:
                examples.append((M,g,[t for t,f in feas.items() if f >> g & 1]))
print("relaxed necessary-filter counts:", dict(counts))
print("surviving (incidence representative, labeled hub graph) pairs:", sum(by_D.values()))
print("by total missing A-B incidences:", sorted(by_D.items()))
print("by hub edge count:", sorted(by_e.items()))
print("distinct surviving hub masks:", len(hub_graphs),
      "of which K2,4:", sum(map(is_k24,hub_graphs)))
print("first examples (six 4-bit missing-A masks, hub edge mask in lex pair order, feasible T masks):", examples)
print("elapsed seconds:", round(time.monotonic()-start,2))
```
