```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import reduce
from operator import or_, and_
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def extend(g, mask):
    v = len(g)
    return tuple(a | (((mask >> i) & 1) << v) for i, a in enumerate(g)) + (mask,)

def p6(g):
    def dfs(v, blocked, depth):
        if depth == 6:
            return True
        nxt = g[v] & ~blocked
        return any(dfs(w, blocked | g[v], depth + 1) for w in bits(nxt))
    return any(dfs(v, 1 << v, 1) for v in range(len(g)))

hexagon = tuple((1 << ((i-1) % 6)) | (1 << ((i+1) % 6)) for i in range(6))
base = extend(hexagon, 9)
assert not p6(base)
# A type records six hexagon adjacencies and adjacency to the planted vertex.
types = [m for m in range(128) if m & 63 and not p6(extend(base, m))]
nodes = len(base) + len(types)
moves = list(base) + types.copy()
for j, m in enumerate(types, 7):
    for i in bits(m):
        moves[i] |= 1 << j
incompatible = []
hist = Counter()
for i, m in enumerate(types):
    g = extend(base, m)
    for j in range(i, len(types)):
        t = types[j]
        ok = [not p6(extend(g, t | (edge << 8))) for edge in (0, 1)]
        hist[tuple(ok)] += 1
        if not any(ok) and i != j:
            incompatible.append((i, j))
        if ok[1]:
            moves[i+7] |= 1 << (j+7)
            moves[j+7] |= 1 << (i+7)
for i in range(nodes):
    moves[i] |= 1 << i

# Relaxation: cops move on the seven pinned vertices, except for immediate
# captures. Robber types may switch along any locally realizable edge, even
# if the switches could not all be realized in the same graph.
triples = list(combinations_with_replacement(range(7), 3))
idx = {c:i for i,c in enumerate(triples)}
dest = [sorted({idx[tuple(sorted(d))] for d in product(
    *(list(bits(base[v] | (1 << v))) for v in c))}) for c in triples]
full = (1 << nodes)-1
safe = [full & ~reduce(or_, (moves[v] for v in c)) for c in triples]
initial = safe.copy()
sizes = [sum(x.bit_count() for x in safe)]
while True:
    pre = [sum(1 << v for v, m in enumerate(moves) if m & s) for s in safe]
    nxt = [s & reduce(and_, (pre[d] for d in ds)) for s,ds in zip(safe,dest)]
    if nxt == safe:
        break
    safe = nxt
    sizes.append(sum(x.bit_count() for x in safe))

def presence_check(rows):
    # Simultaneously realize all starting-triple requirements using a
    # pairwise-compatible collection of types, ignoring higher constraints.
    with Minisat22() as sat:
        for i,j in incompatible:
            sat.add_clause([-i-1, -j-1])
        for row in rows:
            if row & 127 == 0:
                sat.add_clause([i+1 for i in bits(row >> 7)])
        if not sat.solve():
            return "UNSAT"
        return ("SAT", [types[x-1] for x in sat.get_model() if x > 0])

print("admissible hex masks:", sorted({t & 63 for t in types}))
print("admissible seven-bit types:", len(types))
print("type pairs incl repeats, (nonedge legal, edge legal):", sorted(hist.items()))
print("pinned-cop upper relaxation; safe state counts by round:", sizes)
print("initial triples with no permanently safe type:",
      [t for t,s in zip(triples,safe) if not s][:25],
      "total", sum(not s for s in safe))
print("pair-compatible type support before / after fixed point:",
      presence_check(initial), presence_check(safe))
print("tightest starting triples (safe reply masks; negative -1-v denotes pinned vertex v):")
for row,t in sorted(zip(safe,triples), key=lambda x:(x[0].bit_count(),x[1]))[:8]:
    print(t, [types[v-7] if v>=7 else -1-v for v in bits(row)])
```
