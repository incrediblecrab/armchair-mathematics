```python
from itertools import combinations, pairwise
from math import comb
from pysat.solvers import Glucose4

def minimal_clauses(clauses):
    kept = set()
    sizes = set()
    for c in sorted(clauses, key=lambda t: (len(t), t)):
        if not any(s < len(c) and any(t in kept for t in combinations(c, s))
                   for s in sizes):
            kept.add(c)
            sizes.add(len(c))
    return kept

def check_refutation(cnf, proof):
    def masks(c):
        p = m = 0
        for x in c:
            bit = 1 << (abs(x) - 1)
            if x > 0:
                p |= bit
            else:
                m |= bit
        return p, m

    db = [masks(c) for c in cnf]

    def rup(p, m):
        yes, no = m, p  # Assume every literal of the proposed clause false.
        if yes & no:
            return True
        while True:
            before = yes | no
            for pos, neg in db:
                if pos & yes or neg & no:
                    continue
                left = (pos | neg) & ~(yes | no)
                if not left:
                    return True
                if left & (left - 1) == 0:
                    if left & pos:
                        yes |= left
                    else:
                        no |= left
            if (yes | no) == before:
                return False

    additions = 0
    for line in proof:
        words = line.split()
        if not words or words[0] == "d":
            continue  # Retaining deleted clauses preserves a RUP implication.
        assert words[-1] == "0"
        p, m = masks(map(int, words[:-1]))
        assert rup(p, m), ("non-RUP addition", line)
        db.append((p, m))
        additions += 1
    assert rup(0, 0), "No final contradiction"
    return additions

def test(k, n):
    V = range(1, n + 1)
    ends = [i for i in V if i <= 5 or i > n - 5]
    free = dict(zip(combinations(ends, 2), range(1, 46), strict=True))
    edge = [[0] * (n + 1) for _ in range(n + 1)]
    for i, j in combinations(V, 2):
        edge[i][j] = free.get((i, j), -1 if j - i <= 2 else 0)
    # Positive IDs are blue variables; -1 is fixed blue, 0 fixed red.
    red, blue = set(), set()
    nr = nb = 0
    for t in combinations(V, k):
        x = edge[t[0]][t[-1]]
        if x == -1:
            continue
        c = [x] if x else []
        for i, j in pairwise(t):
            x = edge[i][j]
            if x == -1:
                break
            if x:
                c.append(x)
        else:
            nr += 1
            red.add(tuple(sorted(c)))
    for a, b, c, d in combinations(V, 4):
        xs = (edge[a][d], edge[b][d], edge[b][c])
        if 0 not in xs:
            nb += 1
            blue.add(tuple(sorted(-x for x in xs if x > 0)))

    r, b = minimal_clauses(red), minimal_clauses(blue)
    cnf = sorted(r | b, key=lambda c: (len(c), c))
    print(f"k={k} N={n} variables={len(free)}; (red-cycle, blue-path) clauses:",
          f"tuples=({comb(n,k)},{comb(n,4)}) active=({nr},{nb})",
          f"distinct=({len(red)},{len(blue)}) minimal=({len(r)},{len(b)})",
          flush=True)
    with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
        sat = solver.solve()
        if not sat:
            steps = check_refutation(cnf, solver.get_proof())
            print("UNSAT; independently RUP-checked refutation; additions =", steps,
                  flush=True)
        else:
            model = set(solver.get_model())
            flips = {e for e, v in free.items()
                     if (v in model) != (e[1] - e[0] <= 2)}
            print("SAT; flips from blue to red:", sorted(e for e in flips if e[1]-e[0] <= 2),
                  "from red to blue:", sorted(e for e in flips if e[1]-e[0] > 2),
                  flush=True)

            def is_blue(i, j):
                return (j - i <= 2) ^ ((i, j) in flips)

            count_r = sum(not is_blue(t[0], t[-1]) and
                          all(not is_blue(t[i], t[i+1]) for i in range(k-1))
                          for t in combinations(V, k))
            count_b = sum(is_blue(a, d) and is_blue(b, d) and is_blue(b, c)
                          for a, b, c, d in combinations(V, 4))
            print("Independent enumeration: red MC =", count_r, "blue AP =", count_b,
                  flush=True)
            assert count_r == count_b == 0
    return r, b

first = test(8, 23)
second = test(9, 26)
print("Identical minimal clause sets under order-preserving end relabelling:",
      "red =", first[0] == second[0], "blue =", first[1] == second[1])
```
