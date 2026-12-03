```python
from functools import cache
from itertools import combinations
from math import comb
from pysat.solvers import Minisat22

n, target = 32, 14
V = range(n)
edges = list(combinations(V, 2))
bounds = (1, 3, 5, 8, 10, 13, 15, 18, 20, 23, 25, 28)
base = [sum(r <= w for r in bounds) for w in range(n + 1)]

# Phase hint only: no edge is fixed in the SAT instance.
word = tuple(map(int, "02" * 6 + "0" + "4" * 7 + "13" * 6))
assert len(word) == n
hint = {(i, j) for i, j in edges if (word[i] - word[j]) % 5 in (1, 4)}

def exact(red):
    @cache
    def path(i, j, d):
        if (i, j) in red:
            return ()
        if d == 0:
            tails = [(j,)] + [path(h, j, 1) for h in range(i + 1, j)]
            return (i,) + max(tails, key=len)
        tails = [(i,)] + [path(i, h, 0) for h in range(i + 1, j)]
        return (j,) + max(tails, key=len)

    @cache
    def inside(i, j, d):
        if i == j:
            return 1
        return max(len(path(i, j, d)), inside(i + 1, j, d), inside(i, j - 1, d))

    @cache
    def count(i, j, t, d):
        if j - i + 1 < t or (i, j) in red:
            return 0
        if t == 2:
            return 1
        if d == 0:
            return sum(count(h, j, t - 1, 1) for h in range(i + 1, j))
        return sum(count(i, h, t - 1, 0) for h in range(i + 1, j))

    return path, inside, count

def audit(label, red):
    path, inside, count = exact(red)
    triangles = sum((i, j) in red and (i, k) in red and (j, k) in red
                    for i, j, k in combinations(V, 3))
    print(label, "red edges", len(red), "red triangles", triangles, "/", comb(n, 3))
    print("red mask (lex pairs, bit 0 first)", hex(sum(1 << k for k, e in enumerate(edges) if e in red)))
    for d, name in enumerate(("standard", "reflected")):
        longest = max((path(i, j, d) for i, j in edges), key=len)
        assert len(longest) == inside(0, n - 1, d)
        remaining = sorted(longest)
        for k, u in enumerate(longest):
            assert u == remaining.pop(0 if (k + d) % 2 == 0 else -1)
        assert all(tuple(sorted(e)) not in red for e in zip(longest, longest[1:]))
        hits = sum(count(i, j, target, d) for i, j in edges)
        print(name, "AP14 subsets", hits, "/", comb(n, target), "maximum", len(longest),
              "traversal", tuple(u + 1 for u in longest))
    return inside

print("phase word", "".join(map(str, word)))
inside = audit("phase colouring", hint)
sat = Minisat22()
phases = [0]
nclauses = bad_hint = 0

def var(truth):
    v = len(phases)
    phases.append(v if truth else -v)
    return v

def clause(*lits):
    global nclauses, bad_hint
    sat.add_clause(lits)
    nclauses += 1
    bad_hint += not any(phases[abs(x)] == x for x in lits)

edge = {e: var(e in hint) for e in edges}
for i, j, k in combinations(V, 3):
    clause(-edge[i, j], -edge[i, k], -edge[j, k])

pair, state = {}, {}
for w in range(1, n + 1):
    for a in range(n - w + 1):
        b = a + w - 1
        if w >= 2:
            terms = [edge[a, b]]
            if w > 2:
                terms += [pair[a + 1, b], pair[a, b - 1]]
            p = pair[a, b] = var(any(phases[z] > 0 for z in terms))
            for z in terms:
                clause(-z, p)
            clause(-p, *terms)
        for d in (0, 1):
            for t in range(1, min(w, target) + 1):
                q = state[a, b, d, t] = var(inside(a, b, d) >= t)
                if t <= base[w]:
                    clause(q)
                if t == 2:
                    clause(edge[a, b], q)
                if t > 1:
                    clause(-q, state[a, b, d, t - 1])
                if t < w:
                    clause(-state[a + 1, b, d, t], q)
                    clause(-state[a, b - 1, d, t], q)
        for k in range(a, b):
            if a < k:
                for t in range(1, min(target - 1, b - k) + 1):
                    clause(-pair[a, k], -state[k + 1, b, 1, t], state[a, b, 0, t + 1])
            if k + 1 < b:
                for t in range(1, min(target - 1, k - a + 1) + 1):
                    clause(-pair[k + 1, b], -state[a, k, 0, t], state[a, b, 1, t + 1])

# Forward unary counters for |N_red(v) intersect [a,b]|, including external v.
for v in V:
    for a in V:
        previous = []
        degree = 0
        for b in range(a, n):
            if b != v:
                e = edge[min(v, b), max(v, b)]
                degree += phases[e] > 0
                current = []
                for k in range(min(target, len(previous) + 1)):
                    z = var(degree >= k + 1)
                    current.append(z)
                    if k < len(previous):
                        clause(-previous[k], z)
                    if k:
                        clause(-previous[k - 1], -e, z)
                    else:
                        clause(-e, z)
                previous = current
            for t, z in enumerate(previous, 1):
                if t > base[b - a + 1]:
                    for d in (0, 1):
                        clause(-z, state[a, b, d, t])

clause(-state[0, n - 1, 0, target])
print("CNF edge vars", len(edge), "path states", len(state), "total vars", len(phases) - 1,
      "clauses", nclauses, "clauses violated by full phase assignment", bad_hint, flush=True)
sat.set_phases(phases[1:])
sat.conf_budget(50000)
result = sat.solve_limited()
print("unrestricted relaxation SAT result", result, flush=True)
if result is True:
    positive = {z for z in sat.get_model() if z > 0}
    model_red = {e for e, z in edge.items() if z in positive}
    print("returned colouring equals phase colouring", model_red == hint)
    audit("returned colouring", model_red)
sat.delete()
```
