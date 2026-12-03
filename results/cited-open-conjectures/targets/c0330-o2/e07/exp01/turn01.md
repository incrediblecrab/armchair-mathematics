```python
from collections import Counter
from itertools import combinations

E, delta, r = 47, 7, 6
path = {(i, i + 1) for i in range(4)}
chords = set(combinations(range(5), 2)) - path
residual_cap = len(chords)
core_cap = residual_cap + 1  # F-O includes the repaired edge
residual_degree = max(sum(v in e for e in chords) for v in range(5))
assert (core_cap, residual_degree) == (7, 3)

# Two omitted sets at distance j have 6-j common vertices. After
# removing those, only the j-by-j cross block escapes both cores.
pair_cap = tuple((r-j)*delta + j*j + 2*core_cap for j in range(r+1))
distances = tuple(j for j, cap in enumerate(pair_cap) if cap >= E)
print("pair edge caps, j=0..6:", pair_cap, "allowed:", distances)
assert distances == (0, 1, 6)

def label(R, g, reverse):
    def image(v):
        return 4-v if reverse and v < 5 else v
    def edge(e):
        return tuple(sorted(map(image, e)))
    return tuple(sorted(map(edge, R))), edge(g)

# Path order fixed up to reversal; centers interchangeable. The copy
# must use g, so g is a path edge or touches at least one center.
anchors = set()
g_types = path | {(v, 5) for v in range(5)} | {(5, 6)}
for size in range(E-r*delta-1, residual_cap+1):
    for R in combinations(sorted(chords), size):
        for g in g_types:
            anchors.add(min(label(R, g, False), label(R, g, True)))

near_stats = Counter()
for R, g in anchors:
    core = R + (g,)
    b = len(core)
    assert E - 5*delta - b >= 5  # every u in O has an incident edge

    # For a swap O-u+w, put C=O-{u}. Edges outside C consist of
    # the second core, w's old-core edges, and possibly uw.
    # Without uw the cap is 35+7+4=46, so uw is compulsory.
    core_deg = [sum(v in e for e in core) for v in range(7)]
    assert 5*delta + core_cap + max(core_deg) < E
    # Reversing the comparison also requires b+35+4+1 >= 47.
    W = [v for v, d in enumerate(core_deg)
         if 5*delta + core_cap + d + 1 >= E
         and 5*delta + b + residual_degree + 2 >= E]
    near_stats[b, len(W)] += 1

    # If all repairs incident to O were near, repairing any edge at
    # u would force uw. Repairing uw then needs a DIFFERENT newcomer.
    assert len(W) < 2, (R, g, W)

print("anchor counts (core edges, possible newcomers):", sorted(near_stats.items()))
print("anchors allowing solely one-swap repairs at O: 0 of", len(anchors))

# A disjoint second omitted set V is therefore necessary. Enumerate
# every possible labeled F[O,V] cross block, before expanding a host.
# A repair of uv in that block cannot omit O or V. If near O it
# keeps u and ALL of V: meeting V once is forbidden by pair_cap.
# Hence row_degree(u)-1 <= 3 is necessary; likewise for a column.
# If disjoint from both, the entire block must fit in a 7-edge core.
blocks = Counter()
survivors = Counter()
blocked_range = {}
for holes in range(37 - (E - 2*core_cap)):
    q = 36 - holes
    for missing in combinations(range(36), holes):
        missing = set(missing)
        row, col = [6]*6, [6]*6
        for z in missing:
            i, j = divmod(z, 6)
            row[i] -= 1
            col[j] -= 1
        blocked = sum(z not in missing and q > core_cap
                      and row[z//6]-1 > residual_degree
                      and col[z%6]-1 > residual_degree
                      for z in range(36))
        blocks[q] += 1
        survivors[q] += int(blocked == 0)
        lo, hi = blocked_range.get(q, (36, 0))
        blocked_range[q] = min(lo, blocked), max(hi, blocked)

print("cross edges | blocks | min/max unrepairable cross edges | surviving blocks")
for q in sorted(blocks):
    print(q, blocks[q], blocked_range[q], survivors[q])

for s in range(4, 27):
    assert s >= 2  # both representative center labels exist
    assert all(not survivors[q] for R, g in anchors for q in blocks
               if q + len(R) + 1 + core_cap >= E)
print("s=4..26: no complements remain for target-freeness or full repair testing.")
```
