```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Minisat22

word = "576766788800011122233344545"
V = range(27)
edges = list(combinations(V, 2))
idx = {e: i for i, e in enumerate(edges, 1)}
seed = {(i, j): (int(word[i]) - int(word[j])) % 9 not in (0, 1, 8)
        for i, j in edges}

def census(red):
    cycles = sum(red[a,b] and red[b,c] and red[c,d] and red[d,e] and red[a,e]
                 for a,b,c,d,e in combinations(V, 5))
    paths = [(a,b,c,d,e,f,g) for a,b,c,d,e,f,g in combinations(V, 7)
             if not (red[a,g] or red[b,g] or red[b,f] or
                     red[c,f] or red[c,e] or red[d,e])]
    return cycles, paths

cycles, paths = census(seed)
assert (cycles, len(paths)) == (0, 4)
print("seed red edges:", sum(seed.values()), "red MC5:", cycles,
      "blue AP7 vertex sets (1-based):",
      [tuple(i + 1 for i in p) for p in paths], flush=True)

def repair():
    start = monotonic()
    with Minisat22() as sat:
        for a,b,c,d,e in combinations(V, 5):
            sat.add_clause([-idx[a,b], -idx[b,c], -idx[c,d], -idx[d,e], -idx[a,e]])

        # prev[i,j] is forced true by an alternating path on the interval
        # with outer edge (i,j). Odd lengths start left, even lengths right.
        prev = {e: -v for e, v in idx.items()}
        top = len(edges)
        for t in range(3, 8):
            cur = {}
            for i,j in edges:
                if j - i < t - 1:
                    continue
                tail = []
                if t != 7:
                    top += 1
                    cur[i,j] = top
                    tail = [top]
                for h in range(i + 1, j):
                    child = (h,j) if t % 2 else (i,h)
                    if child in prev:
                        sat.add_clause([idx[i,j], -prev[child]] + tail)
            prev = cur

        edit = [top + 1 + v for v in V]
        for (i,j), x in idx.items():
            sat.add_clause([edit[i], edit[j], x if seed[i,j] else -x])

        path_masks = [sum(1 << v for v in p) for p in paths]
        cores = []
        for size in (2, 3):
            eligible = solved = inferred = 0
            for S in combinations(V, size):
                m = sum(1 << v for v in S)
                if not all(m & p for p in path_masks):
                    continue
                eligible += 1
                if any(not (m & c) for c in cores):
                    inferred += 1
                    continue
                locks = [-edit[v] for v in V if v not in S]
                solved += 1
                if sat.solve(assumptions=locks):
                    model = set(sat.get_model())
                    red = {e: x in model for e, x in idx.items()}
                    assert all(red[i,j] == seed[i,j] for i,j in edges
                               if i not in S and j not in S)
                    nc, pp = census(red)
                    mask = sum(1 << (x-1) for e, x in idx.items() if red[e])
                    print("SAT; editable 1-based:", tuple(v+1 for v in S),
                          "red mask (lex pairs, first pair bit 0):", hex(mask),
                          "red MC5 / 80730:", nc, "blue AP7 / 888030:", len(pp),
                          flush=True)
                    assert (nc, len(pp)) == (0, 0)
                    return
                core = sat.get_core() or []
                assert set(core) <= set(locks)
                c = sum(1 << (-lit-edit[0]) for lit in core)
                cores = [old for old in cores if old & c != c]
                cores.append(c)
            print("size", size, "eligible", eligible, "UNSAT calls", solved,
                  "UNSAT by prior core", inferred, "seconds", round(monotonic()-start, 2),
                  flush=True)
repair()
```
