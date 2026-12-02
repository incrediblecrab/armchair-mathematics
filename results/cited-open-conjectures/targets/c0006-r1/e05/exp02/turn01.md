```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22, Glucose3

s = (1, 3, 2, 4, 7, 6, 5)
pairs = [(i, 16-j) for i, j in enumerate(s, 1)]
fibres = pairs + [(8,)]
loc = {v: (f, t) for f, vs in enumerate(fibres) for t, v in enumerate(vs)}

def traversal(vertices):
    v = sorted(vertices)
    return tuple(v[t//2] if t % 2 == 0 else v[-1-t//2] for t in range(len(v)))

def edges(p):
    return zip(p, p[1:])

paths = [traversal(c) for c in combinations(range(1, 16), 13)]
counts = [len(paths)]
for a, b in pairs:
    paths = [p for p in paths if not any({u, v} == {a, b} for u, v in edges(p))]
    counts.append(len(paths))
print("internal survivors on each side:", counts, flush=True)

def layout(run):
    return [(side, v) for first in range(1, 16, run)
            for side in range(2) for v in range(first, first+run)]

# 0 is fixed blue; 64 is fixed red. Other entries are signed red literals.
# Bit 0 selects equal endpoint indices for red; bit 1 selects unequal indices.
def literal(a, b):
    side, u = a
    other, v = b
    i, t = loc[u]
    j, w = loc[v]
    if side == other:
        return 64 if i == j else 0
    if side == 1:
        i, j = j, i
    if i == j == 7:
        return 64
    z = 8*i+j+1
    return z if t != w else -z

def witnesses(M, truebits):
    blue = [[e == 0 or (e != 64 and ((e > 0) != (abs(e) in truebits)))
             for e in row] for row in M]
    @lru_cache(None)
    def dp(i, j, n, low):
        if not blue[i][j]:
            return 100, ()
        w = int(M[i][j] != 0)
        if n == 2:
            return w, ((i, j) if low else (j, i))
        best, tail = 100, ()
        options = (range(i+1, j-n+3) if low else range(i+n-2, j))
        for k in options:
            score, path = dp(k, j, n-1, False) if low else dp(i, k, n-1, True)
            if score < best:
                best, tail = score, path
                if best == 0:
                    break
        if not tail:
            return 100, ()
        return w+best, ((i if low else j),) + tail

    found = {}
    for i in range(18):
        for j in range(i+12, 30):
            _, p = dp(i, j, 13, True)
            if p:
                assert len(set(p)) == 13 and p == traversal(p)
                assert all(blue[u][v] for u, v in edges(p))
                clause = tuple(sorted({M[u][v] for u, v in edges(p)} - {0}))
                assert not any(-z in clause for z in clause)
                found.setdefault(clause, p)
    dp.cache_clear()
    return found

def certify_avoidance(order, truebits):
    # Rebuild red edges directly by inserting the selected matchings.
    n = len(order)
    pos = {p:i for i, p in enumerate(order)}
    red = set()
    def add(a, b):
        red.add(tuple(sorted((pos[a], pos[b]))))
    for side in range(2):
        for a, b in pairs:
            add((side, a), (side, b))
    for i, A in enumerate(fibres):
        for j, B in enumerate(fibres):
            bit = int(8*i+j+1 in truebits)
            for t, a in enumerate(A):
                for w, b in enumerate(B):
                    if (t ^ w) == bit:
                        add((0, a), (1, b))
    tri = sum((a,b) in red and (b,c) in red and (a,c) in red
              for a,b,c in combinations(range(n), 3))
    # Split at the largest selected low vertex p. Append one high and
    # one new low per round; the previous high must be strictly larger.
    total = 0
    for p in range(6, n-6):
        prev = [[0]*n+[1] for _ in range(p+1)]
        for _ in range(6):
            nxt = [[0]*(n+1) for _ in range(p+1)]
            for h in range(p+1, n):
                acc = 0
                for a in range(p+1):
                    if (a,h) not in red:
                        nxt[a][h] = acc
                        acc += sum(prev[a][h+1:])
            prev = nxt
        total += sum(prev[p])
    return len(red), tri, total

def exclusion(run, M, records):
    clauses = list(records)
    with Glucose3() as solver:
        for i, c in enumerate(clauses, 64):
            solver.add_clause([-i, *c])
        sel = list(range(64, 64+len(clauses)))
        assert not solver.solve(assumptions=sel)
        sel = sorted(solver.get_core())
        for i in sel[:]:
            test = [j for j in sel if j != i]
            if not solver.solve(assumptions=test):
                sel = test
        core = [clauses[i-64] for i in sel]

    used = sorted({abs(z) for c in core for z in c})
    print("run", run, "UNSAT; generated/core/used bits:",
          len(clauses), len(core), len(used))
    if len(used) <= 19:
        masks = []
        for c in core:
            pos = sum(1 << used.index(z) for z in c if z > 0)
            neg = sum(1 << used.index(-z) for z in c if z < 0)
            masks.append((pos,neg))
        survivors = sum(all((a & pos) or (~a & neg) for pos,neg in masks)
                        for a in range(1 << len(used)))
        assert survivors == 0
        print("core truth-table survivors:", survivors, "/", 1 << len(used))
    # Each hex mask selects an increasing 13-tuple; vertex 1 is bit 0.
    print("core tuple masks:", " ".join(f"{sum(1<<v for v in records[c]):08x}" for c in core))
    if len(core) <= 12:
        for c in core:
            print("  traversal", tuple(v+1 for v in records[c]), "requires", c)
    print(flush=True)

def test(run):
    started = monotonic()
    order = layout(run)
    M = [[literal(a, b) for b in order] for a in order]
    records = {}
    with Minisat22() as solver:
        while solver.solve():
            bits = {z for z in solver.get_model() if 1 <= z <= 63}
            found = witnesses(M, bits)
            if not found:
                certificate = certify_avoidance(order, bits)
                print("run", run, "bits 1..63:", "".join(str(int(i in bits)) for i in range(1,64)))
                print("(red edges, red triangles, blue ordered AP13):", certificate, flush=True)
                assert certificate[1:] == (0, 0)
                return
            for c in sorted(found, key=lambda x:(len(x), x))[:20]:
                assert c not in records
                solver.add_clause(list(c))
                records[c] = found[c]
            if monotonic()-started > 75:
                print("run", run, "incomplete after", len(records), "valid blocking clauses", flush=True)
                return
    exclusion(run, M, records)

for run in (15, 3, 1):
    test(run)
```
