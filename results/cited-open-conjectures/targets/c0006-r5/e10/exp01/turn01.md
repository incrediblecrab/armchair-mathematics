```python
from itertools import combinations, combinations_with_replacement
from multiprocessing import get_context
from time import monotonic
from pysat.solvers import Solver

# Project each four-path profile to its longest path. Its induced order is
# fixed regardless of how the other three paths interleave with it.
profiles = [p for p in combinations_with_replacement(range(1, 26), 4)
            if sum(p) == 28]
print("four-path profiles by maximum:",
      {m: sum(p[-1] == m for p in profiles) for m in range(7, 26)}, flush=True)

def test_path(n, conn):
    e = {xy: i for i, xy in enumerate(combinations(range(n), 2), 1)}
    with Solver(name="g4") as s:
        for i in range(n - 1):
            s.add_clause([e[i, i+1]])
        for i in range(n - 5):
            s.add_clause([-e[i, i+5]])
        for a,b,c,d,h,f in combinations(range(n), 6):
            s.add_clause([-e[a,b], -e[b,c], -e[c,d], -e[d,h], -e[h,f], -e[a,f]])
            s.add_clause([e[a,f], e[b,f], e[b,h], e[c,h], e[c,d]])
        if s.solve():
            model = set(s.get_model())
            red = {xy for xy, v in e.items() if v in model}
            nr = nb = 0
            for t in combinations(range(n), 6):
                nr += all(tuple(sorted((t[u], t[v]))) in red
                          for u,v in ((0,1),(1,2),(2,3),(3,4),(4,5),(5,0)))
                walk = [t[j] for j in (0,5,1,4,2,3)]
                nb += all(tuple(sorted(xy)) not in red for xy in zip(walk, walk[1:]))
            assert nr == nb == 0 and all((i,i+1) in red for i in range(n-1))
            rows = [hex(sum(1 << (j-i-1) for j in range(i+1,n) if (i,j) in red))
                    for i in range(n-1)]
            conn.send(("SAT", nr, nb, rows))
        else:
            conn.send(("UNSAT",))
    conn.close()

ctx = get_context("fork")
deadline = monotonic() + 260
lo, hi = 6, 26  # 26 is a sentinel, not an UNSAT result
tested = {}
while hi - lo > 1 and monotonic() < deadline - 2:
    choices = [m for m in range(lo+1, hi) if m not in tested]
    if not choices:
        break
    m = min(choices, key=lambda x: (abs(2*x-lo-hi), -x))
    rd, wr = ctx.Pipe(False)
    proc = ctx.Process(target=test_path, args=(m,wr))
    proc.start()
    wr.close()
    wait = min(38, deadline - monotonic())
    if rd.poll(max(0, wait)):
        result = rd.recv()
    else:
        result = ("UNKNOWN",)
    if proc.is_alive():
        proc.terminate()
    proc.join()
    rd.close()
    tested[m] = result[0]
    print("spanning red path", m, result, flush=True)
    if result[0] == "SAT":
        lo = m
    elif result[0] == "UNSAT":
        hi = m
remaining = [p for p in profiles if p[-1] < hi]
print("path projection: excluded", len(profiles)-len(remaining),
      "remaining", len(remaining), "largest verified feasible length", lo,
      "first certified infeasible length", hi if hi < 26 else None, flush=True)
```
