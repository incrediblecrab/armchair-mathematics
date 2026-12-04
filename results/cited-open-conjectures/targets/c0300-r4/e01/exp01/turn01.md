```python
from itertools import combinations
from pysat.solvers import Glucose3

n = 16
chords = [(a, b) for a, b in combinations(range(n), 2)
          if min(b - a, n - (b - a)) >= 3]
edge_masks = [(1 << a) | (1 << b) for a, b in chords]

def var(i, side):
    return 2 * i + 1 + side  # 0 = inside, 1 = outside

structural = [[-var(i, 0), -var(i, 1)] for i in range(len(chords))]
for i, j in combinations(range(len(chords)), 2):
    a, b = chords[i]
    c, d = chords[j]
    if edge_masks[i] & edge_masks[j]:
        structural.extend([ -var(i, s), -var(j, t)]
                          for s in range(2) for t in range(2))
    elif a < c < b < d or c < a < d < b:
        structural.extend([-var(i, s), -var(j, s)] for s in range(2))

cycle_ind = [m for m in range(1 << n)
             if not (m & (m >> 1)) and not ((m & 1) and (m >> (n - 1)))]
sevens = [m for m in cycle_ind if m.bit_count() == 7]
root_sixes = [m for m in cycle_ind if m.bit_count() == 6 and m & 1]
assert (len(chords), len(sevens), len(root_sixes)) == (88, 64, 126)

def hit(m):
    return [var(i, s) for i, e in enumerate(edge_masks) if m & e == e
            for s in range(2)]

print("variables:", 2 * len(chords), "structural clauses:", len(structural))
for label, targets in [("full hypothesis", sevens + root_sixes),
                       ("rooted six-sets alone", root_sixes),
                       ("tightness control: seven-sets alone", sevens)]:
    cnf = structural + [hit(m) for m in targets]
    with Glucose3(bootstrap_with=cnf) as solver:
        sat = solver.solve()
        print(label, "clauses:", len(cnf), "SAT" if sat else "UNSAT", flush=True)
        if sat:
            model = set(solver.get_model())
            selected = [(i, s) for i in range(len(chords)) for s in range(2)
                        if var(i, s) in model]
            survivors = [m for m in cycle_ind
                         if all(m & edge_masks[i] != edge_masks[i] for i, _ in selected)]
            assert set(targets).isdisjoint(survivors)
            print("inside:", [chords[i] for i, s in selected if s == 0],
                  "outside:", [chords[i] for i, s in selected if s == 1])
            print("alpha:", max(m.bit_count() for m in survivors),
                  "alpha through 0:", max(m.bit_count() for m in survivors if m & 1),
                  "surviving six-sets through 0:", len(set(root_sixes) & set(survivors)),
                  "maximum weight (2 on 0, 1 elsewhere):",
                  max(m.bit_count() + (m & 1) for m in survivors))
```
