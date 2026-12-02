```python
from itertools import combinations_with_replacement
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22

N = 128

def cube(x, y, z):
    return {x, y, z, (x+y) % N, (x+z) % N, (y+z) % N, (x+y+z) % N}

def a(r):
    return 1 + r

def f(r):
    return 129 + r

# Certify local cuts directly from the seven subset sums. If x and 64
# are selected, every three-point subset of each four-cycle is forbidden.
cuts = []
for x in (32, 96):
    certified = 0
    for b in range(32):
        cycle = {b, b+32, b+64, b+96}
        for omitted in cycle:
            triple = cycle - {omitted}
            u = (omitted + x) % N
            assert cube(x, x, u) == ({x, 64} | triple)
            certified += 1
        # The cycle consists of two mandatory nonempty fibers. Doubling
        # either would select at least three points of the cycle.
        for r in (b, b+32):
            cuts.append([-a(x), -a(64), -f(r)])
    print(f"x={x}: {certified} three-point subsets certified; "
          f"capacity at most 32*2={32*2}", flush=True)

for odd_count in (9, 10):
    pool = IDPool(start_from=193)
    with Minisat22() as s:
        s.add_clause([-a(0)])  # B(0,0,0) = {0}
        for r in range(64):
            lo, hi, full = a(r), a(r+64), f(r)
            s.append_formula([[lo, hi], [-full, lo], [-full, hi],
                              [full, -lo, -hi], [-full, -a(2*r)]])
        for r, t in combinations_with_replacement(range(64), 2):
            s.add_clause([-v for v in {f(r), f(t), f((r+t) % 64)}])
        for indices, count in ((range(64), 17), (range(1, 64, 2), odd_count)):
            s.append_formula(CardEnc.equals(
                lits=[f(r) for r in indices], bound=count,
                vpool=pool, encoding=EncType.seqcounter).clauses)
        for x, y, z in combinations_with_replacement(range(N), 3):
            s.add_clause([-a(v) for v in cube(x, y, z)])
        s.append_formula(cuts)

        sat = s.solve()
        print(f"odd full fibers={odd_count}, total full fibers=17: "
              f"{'SAT' if sat else 'UNSAT'}", flush=True)
        if sat:
            model = set(s.get_model())
            A = {r for r in range(N) if a(r) in model}
            F = {r for r in range(64) if {r, r+64} <= A}
            ordered_cubes = sum(
                1 for x in A for y in A for z in A if cube(x, y, z) <= A
            )
            print("A =", sorted(A), "F =", sorted(F), "ordered cubes =", ordered_cubes)
            assert all(r in A or r+64 in A for r in range(64))
            assert (len(A), len(F), sum(r % 2 for r in F), ordered_cubes) == (
                81, 17, odd_count, 0)
```
