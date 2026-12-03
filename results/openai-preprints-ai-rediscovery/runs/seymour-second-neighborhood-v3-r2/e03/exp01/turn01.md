```python
from itertools import combinations, permutations, product
from collections import defaultdict
from pysat.solvers import Glucose3

# Enumerate labeled A's. Keep an explicit isomorphism witness for every one.
pairs = list(combinations(range(5), 2))
perms = list(permutations(range(5)))

def relabel(rows, p):
    s = [0] * 5
    for i in range(5):
        for j in range(5):
            if rows[i] >> j & 1:
                s[p[i]] |= 1 << p[j]
    return tuple(s)

witness = {}
reps = []
labeled = 0
for choices in product(range(3), repeat=10):
    rows = [0] * 5
    for (i, j), c in zip(pairs, choices):
        if c == 1:
            rows[i] |= 1 << j
        elif c == 2:
            rows[j] |= 1 << i
    if 0 in rows:
        continue  # Even pointing to all of B cannot give this row degree five.
    rows = tuple(rows)
    labeled += 1
    if rows not in witness:
        reps.append(rows)
        for p in perms:
            witness.setdefault(relabel(rows, p), (rows, p))
    rep, p = witness[rows]
    assert relabel(rep, p) == rows
assert len(witness) == labeled == 16168 and len(reps) == 152
print("explicit permutation coverage:", labeled, "labeled,", len(reps), "representatives", flush=True)

class Gates:
    # Literals +1 and -1 denote true and false.
    def __init__(self):
        self.n = 1
        self.cnf = [[1]]
        self.cache = {}

    def fresh(self):
        self.n += 1
        return self.n

    def clause(self, *xs):
        s = set(xs)
        if 1 in s or any(-x in s for x in s):
            return
        self.cnf.append(sorted(s - {-1}))

    def AND(self, *xs):
        s = set(xs) - {1}
        if -1 in s or any(-x in s for x in s):
            return -1
        if not s:
            return 1
        if len(s) == 1:
            return next(iter(s))
        key = tuple(sorted(s))
        if key not in self.cache:
            z = self.fresh()
            self.cache[key] = z
            for x in key:
                self.clause(-z, x)
            self.clause(z, *(-x for x in key))
        return self.cache[key]

    def OR(self, *xs):
        return -self.AND(*(-x for x in xs))

    def counts(self, xs):
        # t[k] iff at least k nonconstant input literals are true.
        offset = xs.count(1)
        t = [1]
        for x in xs:
            if abs(x) != 1:
                t = [1] + [self.OR(old, self.AND(prev, x))
                           for prev, old in zip(t, t[1:] + [-1])]
        return lambda k: 1 if k <= offset else (t[k-offset] if k-offset < len(t) else -1)

def instance(rows, m):
    g = Gates()
    n = 5 + m
    A, B, S = range(5), range(5, n), range(n)
    e = [[-1] * n for _ in S]
    for i, j in combinations(S, 2):
        if j < 5:
            e[i][j] = 1 if rows[i] >> j & 1 else -1
            e[j][i] = 1 if rows[j] >> i & 1 else -1
        else:
            e[i][j], e[j][i] = g.fresh(), g.fresh()
            g.clause(-e[i][j], -e[j][i])
    deg = [g.counts(row) for row in e]
    for a in A:
        g.clause(deg[a](5))
    # Exterior position j (1-based) is present iff internal degree <= 5-j.
    prefix = {b: [-deg[b](6-j) for j in range(1, 6)] for b in B}
    for b in B:
        g.clause(g.counts(e[b] + prefix[b])(5))
    for a in A:
        internal = [
            g.AND(-e[a][z], g.OR(*(g.AND(e[a][u], e[u][z]) for u in S)))
            for z in S if z != a
        ]
        exterior = [g.OR(*(g.AND(e[a][b], prefix[b][j]) for b in B))
                    for j in range(5)]
        second = g.counts(internal + exterior)
        for k in range(rows[a].bit_count() + m + 1):
            g.clause(-second(k), deg[a](k+1))
    return g

class RUP:
    # Independent trace checker. A deletion can be ignored: retaining a
    # previously derived clause preserves soundness of every subsequent RUP.
    def __init__(self, g):
        self.n = g.n
        self.watch = defaultdict(list)
        self.units = []
        self.empty = False
        for c in g.cnf:
            self.add(c)

    def add(self, c):
        c = list(dict.fromkeys(c))
        if any(-x in c for x in c):
            return
        if not c:
            self.empty = True
        elif len(c) == 1:
            self.units.append(c[0])
        else:
            self.watch[c[0]].append(c)
            self.watch[c[1]].append(c)

    def refutes_negation(self, c):
        if self.empty:
            return True
        val = [0] * (self.n + 1)
        queue = []
        def put(x):
            i, sign = abs(x), (1 if x > 0 else -1)
            if val[i]:
                return val[i] == sign
            val[i] = sign
            queue.append(x)
            return True
        def value(x):
            return val[x] if x > 0 else -val[-x]
        for x in self.units:
            if not put(x):
                return True
        for x in c:
            if not put(-x):
                return True
        h = 0
        while h < len(queue):
            dead = -queue[h]
            h += 1
            ws = self.watch[dead]
            i = 0
            while i < len(ws):
                d = ws[i]
                if d[0] == dead:
                    d[0], d[1] = d[1], d[0]
                assert d[1] == dead
                if value(d[0]) != 1:
                    for j in range(2, len(d)):
                        if value(d[j]) != -1:
                            d[1], d[j] = d[j], d[1]
                            self.watch[d[1]].append(d)
                            ws[i] = ws[-1]
                            ws.pop()
                            break
                    else:
                        if not put(d[0]):
                            return True
                        i += 1
                    continue
                i += 1
        return False

for m in range(5):
    steps = []
    for rows in reps:
        g = instance(rows, m)
        with Glucose3(bootstrap_with=g.cnf, with_proof=True) as solver:
            if solver.solve():
                raise RuntimeError(("SAT; inspect model", rows, m, solver.get_model()))
            trace = solver.get_proof()
        ck = RUP(g)
        count = 0
        for line in trace:
            words = line.split()
            if words[0] == "d":
                continue
            lits = list(map(int, words))
            assert lits[-1] == 0 and all(0 < abs(x) <= g.n for x in lits[:-1])
            c = lits[:-1]
            assert ck.refutes_negation(c), ("failed RUP", m, rows, count, c)
            ck.add(c)
            count += 1
        if not ck.empty:
            assert ck.refutes_negation([]), ("no certified contradiction", m, rows)
            ck.add([])
            count += 1
        assert ck.empty
        steps.append(count)
    print("|B| =", m, "refuted =", len(steps), "RUP additions =", sum(steps),
          "max per instance =", max(steps), flush=True)
```
