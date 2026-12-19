```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
M, H = 16383, 511
weights = np.array([x.bit_count() for x in range(M + 1)], dtype=np.uint8)
anchors = (0, H << 5)
doubletons = tuple((1 << i) | (1 << j) for i, j in combinations(range(5), 2))

def four(x, y):
    return ((x & y) != 0) & ((x & (M ^ y)) != 0) & ((y & (M ^ x)) != 0) & ((x | y) != M)

def base_of(ws):
    return anchors + tuple((1 << i) | (w << 5) for i, w in enumerate(ws))

def valid_base(base):
    edges = [a ^ b for a, b in combinations(base, 2)]
    return (all(5 <= e.bit_count() <= 9 for e in edges)
            and all(four(e, f) for e, f in combinations(edges, 2)))

# Rebuild the catalogue from scratch, now checking actual edge pairs
# instead of the projection-domain implementation of turn 2.
levels = [()]
for k in range(1, 6):
    seen, nxt, tables = set(), [], {}
    for prev in levels:
        col = [sum(((v >> j) & 1) << i for i, v in enumerate(prev)) for j in range(9)]
        for w in range(512):
            d = w.bit_count()
            if d not in (4, 5) or (k <= 3 and d != 4) or (prev and prev[-1].bit_count() > d):
                continue
            key = bytes(sorted(col[j] | (((w >> j) & 1) << (k - 1)) for j in range(9)))
            if key in seen:
                continue
            ws = prev + (w,)
            n4 = sum(v.bit_count() == 4 for v in ws)
            if n4 not in tables:
                tables[n4] = [
                    bytes(sum(((v >> p[i]) & 1) << i for i in range(k))
                          if v < (1 << k) else v for v in range(256))
                    for p in permutations(range(k))
                    if all((i < n4) == (p[i] < n4) for i in range(k))
                ]
            seen.update(bytes(sorted(key.translate(t))) for t in tables[n4])
            if valid_base(base_of(ws)):
                nxt.append(ws)
    levels = nxt
    print("independent catalogue level", k, len(levels), flush=True)

def graph_formula(base):
    c = np.array([b | (w << 5) for b in doubletons for w in range(512)], dtype=np.uint16)
    for a in base:
        d = weights[c ^ a]
        c = c[(d >= 5) & (d <= 9)]
    pairs = list(combinations(base, 2))
    for a, b in pairs:
        for t in base:
            if t != a and t != b:
                c = c[four(a ^ b, c ^ t)]
    groups = [(np.flatnonzero((c & 31) == b) + 1).tolist() for b in doubletons]
    if not all(groups):
        return list(map(int, c)), groups, True
    x, y = c[:, None], c[None, :]
    e = x ^ y
    d = weights[e]
    adj = (d >= 5) & (d <= 9) & ((x & 31) != (y & 31))
    for a, b in pairs:
        adj &= four(e, a ^ b)
        cross = four(x ^ a, y ^ b)
        adj &= cross & cross.T
    i, j = np.nonzero(np.triu(~adj, 1))
    cnf = groups + [[-int(s)-1, -int(t)-1] for s, t in zip(i, j)]
    return list(map(int, c)), cnf, False

# Independent DRUP checker. Original clauses and verified lemmas are the
# only premises. Deletions can be ignored because RUP is monotone.
class Checker:
    def __init__(self, cnf, n):
        self.n, self.watch, self.units, self.empty = n, defaultdict(list), [], False
        for clause in cnf:
            self.add(clause)

    def add(self, clause):
        c = list(dict.fromkeys(clause))
        if not c:
            self.empty = True
        elif len(c) == 1:
            self.units.append(c[0])
        else:
            self.watch[c[0]].append(c)
            self.watch[c[1]].append(c)

    def rup(self, clause):
        if self.empty:
            return True
        val, trail = [0] * (self.n + 1), []
        for l in self.units + [-t for t in clause]:
            if val[abs(l)] == -l:
                return True
            if val[abs(l)] == 0:
                val[abs(l)] = l
                trail.append(l)
        for l in trail:
            dead = -l
            bucket = self.watch[dead]
            i = 0
            while i < len(bucket):
                c = bucket[i]
                if c[0] != dead:
                    assert c[1] == dead
                    c[0], c[1] = c[1], c[0]
                other = c[1]
                if val[abs(other)] != other:
                    j = next((j for j in range(2, len(c)) if val[abs(c[j])] != -c[j]), None)
                    if j is not None:
                        c[0], c[j] = c[j], c[0]
                        bucket[i] = bucket[-1]
                        bucket.pop()
                        self.watch[c[0]].append(c)
                        continue
                    if val[abs(other)] == -other:
                        return True
                    val[abs(other)] = other
                    trail.append(other)
                i += 1
        return False

def verify_unsat(cnf, n, proof):
    ch = Checker(cnf, n)
    steps = 0
    for line in proof:
        if line.startswith("d"):
            continue
        nums = list(map(int, line.split()))
        assert nums and nums[-1] == 0
        clause = nums[:-1]
        assert all(1 <= abs(t) <= n for t in clause)
        assert ch.rup(clause), ("non-RUP lemma", clause)
        ch.add(clause)
        steps += 1
    assert ch.rup([]), "missing contradiction"
    return steps

stats = Counter()
by_weight = Counter()
max_lemmas = 0
for index, ws in enumerate(levels):
    base = base_of(ws)
    cand, cnf, empty_domain = graph_formula(base)
    stats["empty domain"] += int(empty_domain)
    stats["candidate vertices"] += len(cand)
    while True:
        with Solver(name="g4", bootstrap_with=cnf, with_proof=True) as solver:
            sat = solver.solve()
            if not sat:
                lemmas = verify_unsat(cnf, len(cand), solver.get_proof() or [])
                stats["checked UNSAT"] += 1
                stats["checked proof additions"] += lemmas
                max_lemmas = max(max_lemmas, lemmas)
                by_weight[sum(w.bit_count() == 4 for w in ws)] += 1
                break
            pos = set(solver.get_model())
        chosen = [i for i in range(1, len(cand) + 1) if i in pos]
        assert len(chosen) == 10
        rows = base + tuple(cand[i-1] for i in chosen)
        edges = [(i, j, rows[i] ^ rows[j]) for i, j in combinations(range(17), 2)]
        blockers = set()
        for (i, j, e), (k, l, f) in combinations(edges, 2):
            if not four(e, f):
                blockers.add(tuple(sorted(-chosen[t-len(base)]
                                          for t in {i, j, k, l} if t >= len(base))))
        if blockers:
            assert () not in blockers
            stats["relaxed models refined"] += 1
            stats["certified conflict clauses"] += len(blockers)
            cnf.extend(map(list, sorted(blockers)))
        else:
            assert valid_base(rows)
            out = tuple((r ^ (M if r & 8192 else 0)) & 8191 for r in rows)
            ds = [x ^ y for x, y in combinations(out, 2)]
            assert len(set(out)) == 17 and all(
                (e & f) and (e & ~f) and (f & ~e) for e, f in combinations(ds, 2))
            print("VERIFIED 13-BIT COMBINATORIAL COUNTEREXAMPLE:", out, flush=True)
            raise SystemExit
    if (index + 1) % 100 == 0:
        print("extreme cases checked", index + 1, "seconds", round(monotonic()-start, 1), flush=True)

print("extreme-anchor statistics:", dict(stats))
print("checked by singleton weight profile:", sorted(by_weight.items()))
print("maximum proof additions in one case:", max_lemmas)
print("elapsed seconds:", round(monotonic()-start, 2))
```
