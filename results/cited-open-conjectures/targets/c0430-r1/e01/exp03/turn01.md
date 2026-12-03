```python
from itertools import combinations
from pysat.solvers import Minisat22

def test(t):
    n = 6 * t
    # Vertices 0..n-1 are u_i; vertices n..2n-1 are v_i.
    def x(v, c):
        return 4 * v + c + 1

    def double(i):
        return 8 * n + i + 1

    restricted = 9 * n + 1
    N = ([((i - 1) % n, (i + 1) % n, n + i) for i in range(n)] +
         [(n + (i - t) % n, n + (i + t) % n, i) for i in range(n)])
    sides = [[v for v in range(2 * n) if ((v % n + v // n) % 2) == p]
             for p in (0, 1)]
    assert all(len(set(N[v])) == 3 and all(v in N[w] for w in N[v])
               for v in range(2 * n))
    assert all(set(sides[0]).isdisjoint(N[v]) for v in sides[0])

    with Minisat22() as s:
        for v, neighbors in enumerate(N):
            labels = [x(v, c) for c in range(4)]
            s.add_clause(labels)
            for a, b in combinations(labels, 2):
                s.add_clause([-a, -b])
            for c in (1, 2, 3):
                s.add_clause([-x(v, 0)] + [x(w, c) for w in neighbors])
            for w in neighbors:
                if v < w:
                    s.add_clause([-x(v, 0), -x(w, 0)])

        for i in range(n):
            a, b, d = x(i, 0), x(n + i, 0), double(i)
            s.add_clause([-d, -a])
            s.add_clause([-d, -b])
            s.add_clause([d, a, b])

        # With the filter active, deleting any one vertex from either
        # side must still leave a zero on that side.
        for side in sides:
            for omitted in side:
                s.add_clause([-restricted] + [x(v, 0) for v in side if v != omitted])

        # Every spoke has a colored end, so weight n+2 means exactly two
        # doubles. Rotation and reflection put them at 0 and gap <= n/2.
        # A global color permutation then makes u_0 color 1.
        s.add_clause([double(0)])
        s.add_clause([x(0, 1)])
        excluded = [0, 0]
        for gap in range(1, n // 2 + 1):
            fixed = [double(i) if i == gap else -double(i) for i in range(1, n)]
            for k, flag in enumerate((restricted, -restricted)):
                if not s.solve(assumptions=fixed + [flag]):
                    excluded[k] += 1
                    continue
                model = set(s.get_model())
                f = [next(c for c in range(4) if x(v, c) in model)
                     for v in range(2 * n)]
                weight = sum(c != 0 for c in f)
                zeros = [sum(f[v] == 0 for v in side) for side in sides]
                checked = sum(f[v] == 0 and {f[w] for w in N[v]} == {1, 2, 3}
                              for v in range(2 * n))
                assert weight == n + 2 and checked == 2 * n - weight
                assert not k == 0 or min(zeros) >= 2
                print(f"COUNTEREXAMPLE t={t} gap={gap} weight={weight} "
                      f"zeros_by_side={zeros} verified_zero_neighborhoods={checked}")
                print("u[0..6t-1]:", "".join(map(str, f[:n])))
                print("v[0..6t-1]:", "".join(map(str, f[n:])))
                return True
        print(f"t={t} weight={n+2} gap_classes={n//2} "
              f"UNSAT_two_zeros_each={excluded[0]} UNSAT_unrestricted={excluded[1]}",
              flush=True)
        return False

for t in (3, 9, 15):
    if test(t):
        break
```
