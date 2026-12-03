```python
from itertools import combinations
from multiprocessing import get_context
from time import monotonic
from pysat.solvers import Solver, NoSuchSolverError

# The published edge sets are missing. Test a necessary condition for a
# repair without substituting a different seed: leave every final edge free.
# UNSAT excludes repairs of every seed on these labels. SAT needs an
# independent check and does not establish descent from the published seed.
def test(a):
    n = 7 * (a - 1) // 2
    edges = list(combinations(range(n), 2))
    blue = {e: k for k, e in enumerate(edges, 2)}
    top = 1 + len(edges)
    cnf = [[1]]  # literal 1 is true; -1 is false

    def add(*xs):
        if 1 not in xs:
            cnf.append([x for x in xs if x != -1])

    for i, j, k, l in combinations(range(n), 4):
        add(-blue[i, j], -blue[j, k], -blue[k, l], -blue[i, l])

    # F(i,j,t,0): in [i,j] a red t-path starts at the left endpoint,
    # then alternates inward. Direction 1 starts at the right endpoint.
    states = {}
    def F(i, j, t, d):
        nonlocal top
        if t == 1:
            return 1
        if t == a or j - i + 1 < t:
            return -1
        key = (i, j, t, d)
        if key not in states:
            top += 1
            states[key] = top
        return states[key]

    for i, j in edges:
        b = blue[i, j]
        for t in range(2, min(a, j-i+1) + 1):
            for d in (0, 1):
                y = F(i, j, t, d)
                skip = F(i+d, j-(1-d), t, d)
                inward = F(i+(1-d), j-d, t-1, 1-d)
                # y iff skip OR (edge ij is red AND inward).
                add(-skip, y)
                add(b, -inward, y)
                add(-y, skip, -b)
                add(-y, skip, inward)
                add(-y, F(i, j, t-1, d))

    for name in ("cadical195", "glucose4"):
        try:
            solver = Solver(name=name, bootstrap_with=cnf)
            break
        except NoSuchSolverError:
            continue
    else:
        raise RuntimeError("No supported solver")
    with solver:
        print(f"a={a} n={n}: {name}, {top} variables, {len(cnf)} clauses",
              flush=True)
        started = monotonic()
        answer = None
        while monotonic() - started < 119:
            solver.conf_budget(3000)
            answer = solver.solve_limited()
            if answer is not None:
                break
        print(f"a={a}: {('UNKNOWN' if answer is None else 'SAT' if answer else 'UNSAT')}; "
              f"conflicts={solver.accum_stats()['conflicts']}", flush=True)
        if answer is not True:
            return
        positive = {v for v in solver.get_model() if v > 0}
        B = {e for e in edges if blue[e] in positive}

    def isblue(u, v):
        return (min(u, v), max(u, v)) in B

    cycles = sum(isblue(i,j) and isblue(j,k) and isblue(k,l) and isblue(l,i)
                 for i,j,k,l in combinations(range(n), 4))
    alt = [r//2 if r % 2 == 0 else a-1-r//2 for r in range(a)]
    counts = []
    for order in (alt, [a-1-r for r in alt]):
        pairs = list(zip(order, order[1:]))
        counts.append(sum(all(not isblue(s[u], s[v]) for u,v in pairs)
                          for s in combinations(range(n), a)))
    print("blue edges (all others red):", sorted(B), flush=True)
    print("red paths [identity,reflection], blue perimeters:", counts, cycles,
          flush=True)
    assert counts == [0, 0] and cycles == 0

if __name__ == "__main__":
    ctx = get_context("fork")
    for a in (7, 8):
        p = ctx.Process(target=test, args=(a,))
        p.start()
        p.join(139)
        if p.is_alive():
            p.terminate()
            p.join()
            print(f"a={a}: wall-time limit; no conclusion", flush=True)
        elif p.exitcode != 0:
            print(f"a={a}: worker failed with exit {p.exitcode}", flush=True)
```
