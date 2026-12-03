```python
from itertools import combinations
from pysat.solvers import Glucose4

V = range(1, 26)
edges = list(combinations(V, 2))
B = {e: i for i, e in enumerate(edges, 1)}
S = {e: i for i, e in enumerate(edges, 301)}  # S[b,j] means t_b <= j

def certify(blue):
    mc = sum(
        all(e not in blue for e in zip(v, v[1:])) and (v[0], v[-1]) not in blue
        for v in combinations(V, 7)
    )
    ap = sum(
        (a, e) in blue and (b, e) in blue and (b, d) in blue and (c, d) in blue
        for a, b, c, d, e in combinations(V, 5)
    )
    rows = [sum(1 << (j-i-1) for j in range(i+1, 26) if (i, j) not in blue)
            for i in V]
    print(f"red={300-len(blue)} blue={len(blue)} MC7={mc}/480700 AP5={ap}/53130")
    print("red rows:", " ".join(format(r, "x") for r in rows), flush=True)
    return mc, ap

# Starting preferences only; no edge is fixed. A red 7-cycle through six
# blue blocks needs one vertex per block and vertex 25. Guide the search
# toward forcing its successive block choices to be 2,8,12,16,20,24.
seed = {(i, j) for i, j in edges if j <= 24 and (i-1)//4 == (j-1)//4}
for h, source in enumerate((2, 8, 12, 16, 20), 1):
    seed.update((source, j) for j in range(4*h+1, 4*h+4))
seed.update((i, 25) for i in (1, 3, 4, 24))
print("Starting colouring, checked directly:")
certify(seed)

with Glucose4(with_proof=True) as sat:
    for b, j in edges:
        if j > b+1:
            sat.add_clause([-S[b, j-1], S[b, j]])
        # Before the threshold, b must be the last blue predecessor of j.
        for c in range(b+1, j):
            sat.add_clause([S[b, j], -B[b, j], -B[c, j]])
        # After the threshold, b must be the first blue predecessor of j.
        if j > b+1:
            for a in range(1, b):
                sat.add_clause([-S[b, j-1], -B[b, j], -B[a, j]])
    for v in combinations(V, 7):
        sat.add_clause([B[i, j] for i, j in zip(v, v[1:])] + [B[v[0], v[-1]]])

    t = {b: next((j for j in range(b+1, 26)
                  if (b, j) in seed and any((c, j) in seed for c in range(b+1, j))), 26)
         for b in V}
    sat.set_phases([x if e in seed else -x for e, x in B.items()] +
                   [x if t[b] <= j else -x for (b, j), x in S.items()])
    result = sat.solve()  # No assumptions, endpoint constraints, or symmetry breaking.
    print("Unrestricted SAT:", result, sat.accum_stats(), flush=True)
    if result:
        positive = set(x for x in sat.get_model() if x > 0)
        blue = {e for e, x in B.items() if x in positive}
        print("Model differs from starting colouring on", len(seed ^ blue), "edges")
        assert certify(blue) == (0, 0)
```
