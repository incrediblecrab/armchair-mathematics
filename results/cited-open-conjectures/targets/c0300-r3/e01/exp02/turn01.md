```python
from itertools import combinations
from pysat.solvers import Glucose3

for k in (1, 2):
    n, t = 8*k, 3*k
    full = (1 << n) - 1
    cycle_sets = [
        s for s in range(1 << n)
        if not (s & (((s << 1) & full) | (s >> (n-1))))
    ]
    chords = [
        (a, b, side)
        for a, b in combinations(range(n), 2)
        if min(b-a, n-(b-a)) >= 3
        for side in ("inside", "outside")
    ]
    variables = list(enumerate(chords, 1))
    structure = []
    for (i, (a, b, side)), (j, (c, d, other)) in combinations(variables, 2):
        share_endpoint = a in (c, d) or b in (c, d)
        alternate = a < c < b < d or c < a < d < b
        if share_endpoint or (side == other and alternate):
            structure.append([-i, -j])

    def hit(s):
        return [i for i, (a, b, _) in variables if (s >> a) & (s >> b) & 1]

    upper = [hit(s) for s in cycle_sets if s.bit_count() == t+1]
    omit = [hit(s) for s in cycle_sets if s.bit_count() == t and s & 1]
    print(f"n={n}: variables={len(chords)}, structural clauses={len(structure)}, "
          f"size-{t+1} clauses={len(upper)}, rooted size-{t} clauses={len(omit)}")

    for label, extra in (("tightness control", []), ("omitted vertex 0", omit)):
        with Glucose3(bootstrap_with=structure + upper + extra) as solver:
            if not solver.solve():
                print(label, "UNSAT")
                continue
            model = set(solver.get_model())
        chosen = [chord for i, chord in variables if i in model]
        edge_masks = [(1 << a) | (1 << b) for a, b, _ in chosen]
        independent = [s for s in cycle_sets if all(s & e != e for e in edge_masks)]
        alpha = max(s.bit_count() for s in independent)
        rooted = max(s.bit_count() for s in independent if s & 1)
        weighted = max(s.bit_count() + (s & 1) for s in independent)
        assert alpha <= t and (not extra or rooted < t)
        print(label, "SAT; chords=", chosen, "alpha=", alpha,
              "largest set through 0=", rooted, "maximum weight=", weighted,
              "total weight=", n+1)
```
