```python
from itertools import combinations, pairwise, chain
from hashlib import sha256
from pysat.solvers import Glucose3

V = range(25)
keys = [(d, r) for d in range(1, 25) for r in range(min(3, 25 - d))]
bit = {key: 1 << k for k, key in enumerate(keys)}
assert len(keys) == 69
E = [[0] * 25 for _ in V]
for i, j in combinations(V, 2):
    E[i][j] = E[j][i] = bit[j - i, i % 3]

# A true variable means red. Store each clause's support as a bit mask.
paths, cycles = set(), set()
n4 = n9 = 0
for a, b, c, d in combinations(V, 4):
    common = E[a][d] | E[b][c]
    paths.add(common | E[b][d])  # a,d,b,c
    paths.add(common | E[a][c])  # d,a,c,b
    n4 += 1
for a, b, c, d, e, f, g, h, i in combinations(V, 9):
    cycles.add(E[a][b] | E[b][c] | E[c][d] | E[d][e] | E[e][f] |
               E[f][g] | E[g][h] | E[h][i] | E[a][i])
    n9 += 1
assert (n4, n9) == (12650, 2042975)

prune = set()
for l in range(3):
    for r in range(3):
        group = [bit[d, s] for d, s in keys if s == l and (s + d) % 3 == r]
        prune.update(x | y | z for x, y, z in combinations(group, 3))
assert prune <= paths

# A positive clause containing a smaller positive clause is redundant.
def minimal(m):
    s = (m - 1) & m
    while s:
        if s in cycles:
            return False
        s = (s - 1) & m
    return True

def literals(m, sign):
    while m:
        b = m & -m
        yield sign * b.bit_length()
        m ^= b

cnf = [tuple(literals(m, -1)) for m in sorted(paths)]
core_cycles = sorted(filter(minimal, cycles), key=lambda m: (m.bit_count(), m))
cnf.extend(tuple(literals(m, 1)) for m in core_cycles)
print("variables, four-subsets, nine-subsets:", len(keys), n4, n9)
print("distinct path clauses, distinct cycle clauses, minimal cycle clauses:",
      len(paths), len(cycles), len(core_cycles))
print("residue-pair pruning clauses already present:", len(prune), flush=True)

def direct_counts(mask):
    red = [[False] * 25 for _ in V]
    for i, j in combinations(V, 2):
        red[i][j] = red[j][i] = bool(mask & bit[j - i, i % 3])
    path_counts = []
    for order in ((0, 3, 1, 2), (3, 0, 2, 1)):
        path_counts.append(sum(
            all(red[t[u]][t[v]] for u, v in pairwise(order))
            for t in combinations(V, 4)))
    hits, first = 0, None
    for t in combinations(V, 9):
        if not red[t[0]][t[-1]] and all(not red[u][v] for u, v in pairwise(t)):
            hits += 1
            if first is None:
                first = t
    return (*path_counts, hits), first

with Glucose3(bootstrap_with=cnf, with_proof=True) as solver:
    sat = solver.solve()
    if sat:
        mask = sum(1 << (x - 1) for x in solver.get_model() if x > 0)
    else:
        proof = solver.get_proof()

if sat:
    counts, first = direct_counts(mask)
    assert counts == (0, 0, 0)
    print("SAT; red mask (bit 0 first in lexicographic (gap,residue) order):", hex(mask))
    print("red classes:", [key for key in keys if mask & bit[key]])
    print("direct counts (red forward, red reflected, blue perimeter):", counts)
else:
    # Independent RUP replay. Ignore deletions: retaining proved clauses is sound.
    watches = [[] for _ in range(139)]
    units = []
    def attach(c):
        c = list(dict.fromkeys(c))
        if len(c) == 1:
            units.append(c[0])
        else:
            assert len(c) >= 2
            watches[c[0]].append(c)
            watches[c[1]].append(c)

    def rup(c):
        val, trail = [0] * 139, []
        for l in chain(units, (-x for x in c)):
            if val[l] < 0:
                return True
            if val[l] == 0:
                val[l], val[-l] = 1, -1
                trail.append(l)
        for t in trail:
            f = -t
            bucket = watches[f]
            k = 0
            while k < len(bucket):
                q = bucket[k]
                if q[1] != f:
                    assert q[0] == f
                    q[0], q[1] = q[1], q[0]
                u = q[0]
                if val[u] <= 0:
                    for j in range(2, len(q)):
                        if val[q[j]] >= 0:
                            q[1], q[j] = q[j], q[1]
                            watches[q[1]].append(q)
                            bucket[k] = bucket[-1]
                            bucket.pop()
                            break
                    else:
                        if val[u] < 0:
                            return True
                        val[u], val[-u] = 1, -1
                        trail.append(u)
                        k += 1
                    continue
                k += 1
        return False

    for clause in cnf:
        attach(clause)
    checked = 0
    digest = sha256()
    for line in chain(proof, ("0",)):
        if line.startswith("d"):
            continue
        row = list(map(int, line.split()))
        assert row[-1] == 0 and all(1 <= abs(l) <= 69 for l in row[:-1])
        clause = row[:-1]
        assert rup(clause), ("failed RUP", checked + 1, clause)
        checked += 1
        digest.update((" ".join(map(str, row)) + "\n").encode())
        if not clause:
            break
        attach(clause)
    print("UNSAT; checked RUP additions through empty clause:", checked)
    print("SHA256 of checked additions:", digest.hexdigest())
    seed = sum(bit[key] for key in keys if key[0] <= 2)
    counts, first = direct_counts(seed)
    assert counts == (0, 0, 1) and first == tuple(range(0, 25, 3))
    print("gap<=2 seed: red mask, direct counts, unique blue perimeter:",
          hex(seed), counts, first)
    print("Exact minimum blue perimeters among red-path-free period-three masks: 1")
```
