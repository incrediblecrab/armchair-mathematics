```python
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations

# Explore the zero-cost part of the min-plus DP to closure over ALL words.
# Each symbol starts at p, with vertices through p already introduced.
# "*" means 3*. A preceding 2 deletes (p-2,p+1), even across word boundaries.
def inputs(prev, symbol):
    first = 0 if prev == "start" else 2 if prev == "2" else 6
    second = 3 if prev == "start" else 7
    return (first, second) + {"2": (), "3": (5,), "*": (1,), "end": ()}[symbol]

# Color x and open-neighbor mask m are encoded as 16*x+m. Once three
# colors have been seen the mask can be saturated permanently.
sat = [(e & 48) | (15 if (e & 15).bit_count() >= 3 else e & 15) for e in range(64)]
tables = []
for pi in permutations(range(4)):
    mt = [sum(1 << pi[x] for x in range(4) if m & (1 << x)) for m in range(16)]
    tables.append([(pi[e >> 4] << 4) | mt[e & 15] for e in range(64)])

@lru_cache(None)
def canonical(k):
    a, b, c = k >> 12, (k >> 6) & 63, k & 63
    return min((t[a] << 12) | (t[b] << 6) | t[c] for t in tables)

@lru_cache(None)
def zero_extensions(k, r, need):
    a, b, c = k >> 12, (k >> 6) & 63, k & 63
    m = ((1 << (a >> 4) if r & 4 else 0) |
         (1 << (b >> 4) if r & 2 else 0) |
         (1 << (c >> 4) if r & 1 else 0))
    out = set()
    for x in range(4):
        h = 1 << x
        if ((a & 15) | (h if r & 4 else 0)).bit_count() < need:
            continue
        b1 = sat[b | (h if r & 2 else 0)]
        c1 = sat[c | (h if r & 1 else 0)]
        out.add(canonical((b1 << 12) | (c1 << 6) | sat[(x << 4) | m]))
    return tuple(out)

@lru_cache(maxsize=8192)
def introduce(counts, S, r):
    a, b, c = counts
    need = min(3, a + bool(r & 4))
    counts1 = (min(3, b + bool(r & 2)), min(3, c + bool(r & 1)), r.bit_count())
    return counts1, frozenset(j for k in S for j in zero_extensions(k, r, need))

def advance(node, symbol):
    prev, counts, S = node
    for r in inputs(prev, symbol):
        counts, S = introduce(counts, S, r)
    return ("2" if symbol == "2" else "other"), counts, S

def accepting(node):
    _, counts, S = advance(node, "end")  # terminal cap, NOT an extra letter
    return any(all(((k >> shift) & 15).bit_count() >= d
                   for shift, d in zip((12, 6, 0), counts)) for k in S)

# Two dummy vertices of degree zero precede vertex 0, initially colored 0.
root = ("start", (0, 0, 0), frozenset([0]))
queue = deque([(root, "")])
seen = {root}
depths, sizes = Counter(), Counter()
edges = 0
while queue:
    node, w = queue.popleft()
    depths[len(w)] += 1
    sizes[len(node[2])] += 1
    if not accepting(node):
        print("REJECTED shortest word:", repr(w), "n:", 3 + sum(2 if a == "2" else 3 for a in w),
              "frontier size:", len(node[2]), flush=True)
        break
    for a in "23*":
        nxt = advance(node, a)
        edges += 1
        if nxt not in seen:
            seen.add(nxt)
            queue.append((nxt, w + a))
    if len(seen) > 20000:
        print("Closure budget reached; NOT a universal certificate.", flush=True)
        break
else:
    print("CLOSED: every reachable node accepts the terminal cap.")
print("discovered", len(seen), "processed", sum(depths.values()), "symbol transitions", edges)
print("processed by shortest word length", sorted(depths.items()))
print("frontier orbit counts (min,max)", (min(sizes), max(sizes)))
```
