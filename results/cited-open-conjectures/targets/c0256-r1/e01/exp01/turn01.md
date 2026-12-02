```python
from itertools import combinations_with_replacement
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N = 64
R = range(N)

def cube_count(A):
    return sum(
        sum((z+x) % N in A and (z+y) % N in A and (z+x+y) % N in A
            for z in A)
        for x in A for y in A if (x+y) % N in A
    )

# Variable r+1 means residue r belongs to A. Auxiliary variables start at 65.
card = CardEnc.equals(lits=[r+1 for r in range(0, N, 2)], bound=20,
                      top_id=N, encoding=EncType.seqcounter)
unsat, feasible = [], []
overlap_profiles = set()
with Solver(name="g4", bootstrap_with=card.clauses) as solver:
    solver.add_clause([2+1])
    solver.add_clause([4+1])
    for x, y, z in combinations_with_replacement(R, 3):
        cube = {x, y, z, (x+y) % N, (x+z) % N, (y+z) % N, (x+y+z) % N}
        solver.add_clause([-(r+1) for r in sorted(cube)])

    for s in range(32):
        missing = {(s+3*i) % 32 for i in range(11)}
        odds = {2*j+1 for j in range(32) if j not in missing}
        assumptions = [r+1 if r in odds else -(r+1) for r in range(1, N, 2)]
        if solver.solve(assumptions=assumptions):
            model = set(solver.get_model())
            A = {r for r in R if r+1 in model}
            C = cube_count(A)
            print("SAT phase:", s, "A:", sorted(A), "|A|:", len(A), "C(A):", C)
            assert len(A) == 41 and {2, 4} <= A and {r for r in A if r % 2} == odds
            assert C == 0
            feasible.append(s)
        else:
            unsat.append(s)

        # Independent arithmetic certificate data, after dilation by 11.
        J = {(11*r % N)//2 for r in odds}
        pair_steps = (1, -1, 2, -2, 3, -3, 4, -4)
        pairs = tuple(sum((j+k) % 32 in J for j in J) for k in pair_steps)
        runs = tuple(sum((j+k) % 32 in J and (j+2*k) % 32 in J for j in J)
                     for k in (5, 6, 7, 8))
        overlap_profiles.add((pairs, runs))

print("UNSAT phases:", unsat)
print("Feasible phases:", feasible)
print("Distinct (pair counts for ±1 through ±4, run counts for 5 through 8):",
      sorted(overlap_profiles))
control = {r for r in R if r % 8 in {1, 3, 4, 5, 7}}
print("Equality control A:", sorted(control), "|A|:", len(control), "C(A):", cube_count(control))
```
