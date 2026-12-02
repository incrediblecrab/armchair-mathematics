```python
import json
import tempfile
import time
from pathlib import Path

src = r'''
from functools import lru_cache
from itertools import combinations
from pysat.solvers import Glucose4

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

@lru_cache(None)
def capacities(o, inside, outside):
    # For each EXACT number m of forbidden matched sinks, largest
    # feasible number n of forbidden ordinary sinks (-1 if none).
    def contribution(ds, a, b):
        return sum(min(d, b + min(d-1, a)) for d in ds)
    ans = []
    for m in range(3):
        best = -1
        for n in range(o, -1, -1):
            if all(3*a + 4*b <= contribution(outside, a, b)
                   + contribution(inside, max(0, a-m), max(0, b-n))
                   for a in range(3) for b in range(o+1)):
                best = n
                break
        ans.append(best)
    return tuple(ans)

@lru_cache(12)
def options(ds, o, low_rows):
    result = []
    for s in range(1 << len(ds)):
        inside = tuple(sorted(ds[i] for i in bits(s)))
        outside = tuple(sorted(ds[i] for i in range(len(ds)) if not (s >> i & 1)))
        bound = capacities(o, inside, outside)
        groups = [[] for _ in range(o+3)]
        for t in range(1 << (o+2)):
            if (t >> 2).bit_count() > bound[(t & 3).bit_count()]:
                continue
            if low_rows:
                ban = sum(s << (6*u) for u in bits(t))
            else:
                ban = sum(t << (30+6*u) for u in bits(s))
            groups[t.bit_count()].append((t & 3, ban))
        result.append(groups)
    return result

@lru_cache(8)
def core_cuts(h):
    out = []
    for i in range(1, 128):
        once, twice = 0, 0
        for u in bits(i):
            twice |= once & h[u]
            once |= h[u]
        for j in range(1, 64):
            c = j & once
            n = 10 - i.bit_count() - j.bit_count()
            if n < 0 or j & twice or c.bit_count() != 1:
                continue
            v = c.bit_length()-1
            u = next(u for u in bits(i) if h[u] & c)
            out.append((i, j, 6*u+v, n))
    return out

def cut_lists(h, ex):
    rd = tuple(5-r.bit_count() for r in h)
    cd = tuple(5+int(v == ex)-sum(r >> v & 1 for r in h) for v in range(6))
    left = options(cd, 3, True)
    right = options(rd, 4, False)
    cuts = {6*u+v: set() for u in range(7) for v in bits(h[u])}
    for i, j, e, n in core_cuts(h):
        acc = cuts[e]
        for a in range(max(0, n-6), min(n, 5)+1):
            for am, ax in left[j][a]:
                for bm, bx in right[i][n-a]:
                    if not am & bm:
                        acc.add(ax | bx)
    return rd, cd, cuts

def exact(add, xs, n):
    xs = list(xs)
    if not 0 <= n <= len(xs):
        add([])
        return
    for ss in combinations(xs, n+1):
        add([-x for x in ss])
    for ss in combinations(xs, len(xs)-n+1):
        add(list(ss))

def low_high(u, v):
    return 1+6*u+v

def high_low(u, v):
    return 31+6*u+v

def formula(h, ex, good):
    rd, cd, cuts = cut_lists(h, ex)
    assert sorted(e for e in good if all(cuts[f] for f in cuts if f != e)) == sorted(good)
    s = Glucose4()
    add = s.add_clause
    for u in range(5):
        exact(add, (low_high(u,v) for v in range(6)), 3+int(u >= 2))
    for v in range(6):
        exact(add, (low_high(u,v) for u in range(5)), cd[v])
        add([low_high(u,v) for u in range(2,5)])
    for u in range(7):
        exact(add, (high_low(u,v) for v in range(6)), rd[u])
        add([high_low(u,v) for v in range(2,6)])
    for v in range(6):
        exact(add, (high_low(u,v) for u in range(7)), 3+int(v >= 2))

    top = 72
    def new():
        nonlocal top
        top += 1
        return top

    z = {e:new() for e in good}
    exact(add, z.values(), 1)
    memo = {}
    split = (1 << 30)-1
    def absent(m):
        if m in memo:
            return memo[m]
        if m & (m-1) == 0:
            return -m.bit_length()
        w = new()
        memo[m] = w
        if m & split and m >> 30:
            add([-w, absent(m & split)])
            add([-w, absent(m & ~split)])
        else:
            for a in bits(m):
                add([-w, -(1+a)])
        return w

    for e, masks in cuts.items():
        if 0 not in masks:
            add(([z[e]] if e in z else []) + [absent(m) for m in sorted(masks)])
    return s, z, sum(map(len, cuts.values()))
'''
with tempfile.NamedTemporaryFile("w", dir=".", prefix="h12_solver_", suffix=".py",
                                 delete=False) as f:
    f.write(src)
    script = f.name
exec(compile(src, script, "exec"))
data = json.loads
cases = [data(l) for l in Path("heavy12_rgvoft01.jsonl").read_text().splitlines()]
start = time.monotonic()
counts = {"SAT": 0, "UNSAT": 0, "UNKNOWN": 0}
with tempfile.NamedTemporaryFile("w", dir=".", prefix="h12_relaxed_", suffix=".jsonl",
                                 delete=False) as out:
    print("solver", script, "results", out.name, flush=True)
    total_masks = max_masks = 0
    for idx, (h, ex, good) in enumerate(cases):
        solver, z, nmask = formula(tuple(h), ex, good)
        total_masks += nmask
        max_masks = max(max_masks, nmask)
        with solver:
            solver.conf_budget(20000)
            sat = solver.solve_limited()
            status = {True:"SAT", False:"UNSAT", None:"UNKNOWN"}[sat]
            counts[status] += 1
            print(json.dumps([idx, status, nmask]), file=out)
        if (idx+1) % 100 == 0:
            out.flush()
            print(idx+1, counts, "seconds", round(time.monotonic()-start, 1), flush=True)
        if time.monotonic()-start > 225:
            break
print("processed", idx+1, "of", len(cases), counts,
      "total witness masks", total_masks, "max per case", max_masks,
      "seconds", round(time.monotonic()-start, 2))
```
