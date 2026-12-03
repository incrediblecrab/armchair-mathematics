```python
from itertools import combinations, permutations
from collections import Counter

# First-copy roles in W: centers 0..3, ordered path 4..9.
pairs = set(combinations(range(10), 2))
required = {(i, j) for i, j in pairs if i < 4 or j == i + 1}
chords = pairs - required
assert (len(required), len(chords)) == (35, 10)

# In B use local labels 0..5 with uv = 01. Up to relabeling B,
# the degree-seven outsider w is either 0 (endpoint) or 2 (nonendpoint).
row_supply = {}
for w in (0, 2):
    f_row = tuple(8 - int(i == w) - int(i < 2) for i in range(6))
    assert sum(f_row) == 45
    row_supply[w] = tuple(10 - x for x in f_row)  # available G-edges to W

# Enumerate the roles of all B vertices used by a putative second copy.
# The W vertices may take arbitrary remaining roles. Before assigning
# their labels, each B row must supply every required edge to a W role.
adj = [sum(1 << j for j in range(10) if tuple(sorted((i, j))) in required)
       for i in range(10)]
stats = {(w, p): [0, 0, 0, None] for w in (0, 2) for p in range(2, 7)}
for p in range(2, 7):
    for roles in combinations(range(10), p):
        w_roles = 1023 ^ sum(1 << j for j in roles)
        demand = {j: (adj[j] & w_roles).bit_count() for j in roles}
        for extra in combinations(range(2, 6), p - 2):
            rows = (0, 1) + extra
            for placement in permutations(roles):
                if not (adj[placement[0]] & (1 << placement[1])):
                    continue  # uv must be a required edge, not just a chord
                for w, supply in row_supply.items():
                    st = stats[w, p]
                    deficit = [max(0, demand[j] - supply[i])
                               for i, j in zip(rows, placement)]
                    gap = sum(deficit)
                    st[0] += 1
                    st[1] += all(not d for j, d in zip(placement, deficit) if j < 4)
                    st[2] += (gap == 0)
                    st[3] = gap if st[3] is None else min(st[3], gap)

print("w, number of B vertices used, placements using uv, pass B-center rows,"
      " pass all B rows, minimum total row deficit")
for (w, p), st in stats.items():
    print(("endpoint" if w == 0 else "nonendpoint"), p, *st)

# Apply the shared row screen to every labeled first edge, omitted chord,
# and choice of w. Do not remove the first marked edge from F[W].
cases, surviving_cases = Counter(), Counter()
for e in required:
    kind = "center-center" if e[1] < 4 else "center-path" if e[0] < 4 else "path-path"
    for omitted in chords:
        f_w = (chords - {omitted}) | {e}
        assert len(f_w) == 10 and 1 + 45 + len(f_w) == 56
        for w in range(6):
            rep = 0 if w < 2 else 2
            cases[kind] += 1
            surviving_cases[kind] += any(stats[rep, p][2] for p in range(2, 7))
print("first edge, labeled cases, cases requiring a column-capacity/flow test")
for kind in ("center-center", "center-path", "path-path"):
    print(kind, cases[kind], surviving_cases[kind])
```
