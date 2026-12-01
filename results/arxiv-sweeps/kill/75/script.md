```python
import time

START = time.monotonic()
SEARCH_END = START + 825
VERIFY_END = START + 875
deadline = SEARCH_END

import json
from collections import deque
from functools import lru_cache
from itertools import combinations
from math import comb


class Timeout(Exception):
    pass


class Capacity(Exception):
    pass


def poll():
    if time.monotonic() >= deadline:
        raise Timeout()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prediction(k, ell):
    return ((2 * k - 1) * (ell - 1) + 1) // 2


# Strict reading: embeddings are increasing, not necessarily consecutive or
# induced; AP starts at the least label. Only specified edges constrain colours.
# Avoidability is hereditary under vertex deletion, so the two endpoints suffice.
# No conjecture-specific checked range was reported. We extend the suggested
# rectangle in both directions of growth, without claiming any case is novel.
SEED = 512
BATCH = 48
MAX_ROWS = 16000
MAX_CELLS = 250000


class Database:
    def __init__(self, k, ell, n):
        self.k, self.ell, self.n = k, ell, n
        self.var = [[0] * (n + 1) for _ in range(n + 1)]
        v = 0
        for a in range(1, n + 1):
            poll()
            for b in range(a + 1, n + 1):
                v += 1
                self.var[a][b] = self.var[b][a] = v
        self.nvars = v
        self.clauses = []
        self.rows = []
        self.seen = set()
        self.cells = 0

    def add(self, clause, row):
        cost = len(clause) + len(row)
        if len(self.rows) >= MAX_ROWS or self.cells + cost > MAX_CELLS:
            raise Capacity()
        self.cells += cost
        i = len(self.rows)
        self.rows.append(row)
        self.clauses.append(clause)
        return i

    def axiom(self, kind, vertices):
        row = (kind,) + vertices
        require(row not in self.seen, "A model violated an existing axiom")
        if kind == "M":
            clause = [-self.var[vertices[i - 1]][v]
                      for i, v in enumerate(vertices)]
        else:
            m = len(vertices)
            walk = [vertices[i // 2] if i % 2 == 0 else vertices[m - 1 - i // 2]
                    for i in range(m)]
            clause = [self.var[a][b] for a, b in zip(walk, walk[1:])]
        self.add(clause, row)
        self.seen.add(row)

    def seed(self, kind, m):
        # Stream short spans first. Never allocate the family of embeddings.
        count = 0
        for span in range(m - 1, self.n):
            poll()
            for a in range(1, self.n - span + 1):
                poll()
                for inner in combinations(range(a + 1, a + span), m - 2):
                    poll()
                    self.axiom(kind, (a,) + inner + (a + span,))
                    count += 1
                    if count == SEED:
                        return count == comb(self.n, m)
        return True

    def separate(self, kind, m, model):
        # For each outer pair find one violated axiom, if any. An MC needs
        # an exact-length increasing red path in addition to its closing edge.
        # An AP successively shrinks the open interval between its last extrema.
        cycle = kind == "M"

        def red(a, b):
            return model[self.var[a][b]] == 1

        @lru_cache(maxsize=8192)
        def inside(a, b, left):
            poll()
            if left == 0:
                return () if not cycle or red(a, b) else None
            low = cycle or (m - left) % 2 == 0
            previous = a if cycle or not low else b
            choices = (range(a + 1, b - left + 1) if low
                       else range(b - 1, a + left - 1, -1))
            for x in choices:
                poll()
                if red(previous, x) != cycle:
                    continue
                rest = inside(x, b, left - 1) if low else inside(a, x, left - 1)
                if rest is not None:
                    return (x,) + rest
            return None

        hits = 0
        try:
            for a in range(1, self.n - m + 2):
                poll()
                for b in range(a + m - 1, self.n + 1):
                    poll()
                    if red(a, b) != cycle:
                        continue
                    mid = inside(a, b, m - 2)
                    if mid is not None:
                        self.axiom(kind, (a,) + tuple(sorted(mid)) + (b,))
                        hits += 1
                        if hits == BATCH:
                            return hits
            return hits
        finally:
            inside.cache_clear()


class Solver:
    """Bounded CDCL; each learned clause records its resolution parents."""

    def __init__(self, db):
        self.db = db
        d = db.nvars
        self.val = [0] * (d + 1)
        self.level = [0] * (d + 1)
        self.reason = [-1] * (d + 1)
        self.phase = [0] * (d + 1)
        self.score = [0] * (d + 1)
        # Python negative indices give disjoint watch lists for negative literals.
        self.watch = [[] for _ in range(2 * d + 1)]
        self.trail = []
        self.limits = []
        self.q = 0

    def value(self, lit):
        return self.val[lit] if lit > 0 else -self.val[-lit]

    def assign(self, lit, reason):
        v = abs(lit)
        require(not self.val[v], "Duplicate trail assignment")
        self.val[v] = self.phase[v] = 1 if lit > 0 else -1
        self.level[v] = len(self.limits)
        self.reason[v] = reason
        self.trail.append(lit)

    def attach(self, i):
        c = self.db.clauses[i]
        if len(c) >= 2:
            self.watch[c[0]].append(i)
            self.watch[c[1]].append(i)

    def propagate(self):
        while self.q < len(self.trail):
            poll()
            bad = -self.trail[self.q]
            self.q += 1
            w = self.watch[bad]
            i = 0
            while i < len(w):
                poll()
                ci = w[i]
                c = self.db.clauses[ci]
                if c[1] != bad:
                    c[0], c[1] = c[1], c[0]
                other = c[0]
                if self.value(other) > 0:
                    i += 1
                    continue
                for j in range(2, len(c)):
                    if j % 64 == 0:
                        poll()
                    if self.value(c[j]) >= 0:
                        c[1], c[j] = c[j], c[1]
                        self.watch[c[1]].append(ci)
                        w[i] = w[-1]
                        w.pop()
                        break
                else:
                    if self.value(other) < 0:
                        return ci
                    self.assign(other, ci)
                    i += 1
        return -1

    def undo(self, to):
        if to == len(self.limits):
            return
        cut = self.limits[to]
        while len(self.trail) > cut:
            poll()
            v = abs(self.trail.pop())
            self.val[v] = 0
            self.reason[v] = -1
            self.level[v] = 0
        del self.limits[to:]
        self.q = min(self.q, cut)

    def learn(self, conflict):
        level = len(self.limits)
        clause = set(self.db.clauses[conflict])
        parents = ["R", conflict]
        at_level = sum(self.level[abs(x)] == level for x in clause)
        keep = int(level != 0)
        pos = len(self.trail)
        while at_level > keep:
            poll()
            while pos and -self.trail[pos - 1] not in clause:
                poll()
                pos -= 1
            require(pos > 0, "Invalid resolution trail")
            pos -= 1
            p = self.trail[pos]
            reason = self.reason[abs(p)]
            require(reason >= 0 and self.level[abs(p)] == level,
                    "Invalid implication reason")
            parents.append(reason)
            clause.remove(-p)
            at_level -= 1
            for j, x in enumerate(self.db.clauses[reason]):
                if j % 64 == 0:
                    poll()
                if x != p and x not in clause:
                    clause.add(x)
                    at_level += int(self.level[abs(x)] == level)

        require(at_level == keep, "Conflict at wrong decision level")
        ordered = sorted(clause, key=lambda x: (-self.level[abs(x)], abs(x)))
        i = self.db.add(ordered, parents)
        if level == 0:
            require(not ordered, "Root conflict did not derive the empty clause")
            return False
        for j, x in enumerate(ordered):
            if j % 64 == 0:
                poll()
            self.score[abs(x)] += 32
        self.undo(self.level[abs(ordered[1])] if len(ordered) > 1 else 0)
        self.attach(i)
        self.assign(ordered[0], i)
        return True

    def run(self):
        conflict = -1
        for i, c in enumerate(self.db.clauses):
            poll()
            for j, x in enumerate(c):
                if j % 64 == 0:
                    poll()
                self.score[abs(x)] += 1
                self.phase[abs(x)] += 1 if x > 0 else -1
            self.attach(i)
            if len(c) == 1:
                x = c[0]
                if self.value(x) < 0:
                    conflict = i
                    break
                if not self.value(x):
                    self.assign(x, i)

        conflicts = 0
        while True:
            poll()
            if conflict < 0:
                conflict = self.propagate()
            if conflict >= 0:
                if not self.learn(conflict):
                    return None
                conflicts += 1
                conflict = -1
                if conflicts % 128 == 0:
                    self.undo(0)
                    for v in range(1, len(self.score)):
                        if v % 64 == 0:
                            poll()
                        self.score[v] //= 2
                continue

            best, score = 0, -1
            for v in range(1, len(self.val)):
                if v % 64 == 0:
                    poll()
                if not self.val[v] and self.score[v] > score:
                    best, score = v, self.score[v]
            if not best:
                return self.val
            self.limits.append(len(self.trail))
            self.assign(best if self.phase[best] >= 0 else -best, -1)


def solve(k, ell, n):
    db = Database(k, ell, n)
    full_m = db.seed("M", k)
    full_a = db.seed("A", ell)
    while True:
        poll()
        model = Solver(db).run()
        if model is None:
            return db, None
        added = 0 if full_m else db.separate("M", k, model)
        if not full_a:
            added += db.separate("A", ell, model)
        if not added:
            return db, model


# Independent definition and checkers: no use of solver variables, watches,
# learned clauses, separation recurrences, or the solver's AP index formula.
def reference_pattern(kind, labels):
    if kind == "M":
        return labels, list(zip(labels, labels[1:])) + [(labels[0], labels[-1])]
    require(kind == "A", "Unknown pattern")
    unused = deque(labels)
    path = []
    while unused:
        poll()
        path.append(unused.popleft())
        if unused:
            path.append(unused.pop())
    return path, list(zip(path, path[1:]))


def has_embedding(kind, size, n, red):
    # Direct existential assignment of host labels. Keep an assigned image
    # only until its last incident constraint is tested. For these traversal
    # orders at most two assigned images remain live at any depth.
    labels = list(range(size))
    order, edges = reference_pattern(kind, labels)
    constraints = [(i, i + 1, "<") for i in range(size - 1)]
    constraints.extend((i, j, kind) for i, j in edges)
    live, tests = [], []
    done = set()
    for p in order:
        poll()
        frontier = set()
        for i, j, _ in constraints:
            if (i in done) != (j in done):
                frontier.add(i if i in done else j)
        live.append(sorted(frontier))
        done.add(p)
        tests.append([(i, j, op) for i, j, op in constraints
                      if p in (i, j) and i in done and j in done])
    live.append([])

    @lru_cache(maxsize=32768)
    def visit(depth, images):
        poll()
        if depth == size:
            return True
        env = dict(zip(live[depth], images))
        for x in range(1, n + 1):
            poll()
            env[order[depth]] = x
            for i, j, op in tests[depth]:
                a, b = env[i], env[j]
                if op == "<":
                    if not a < b:
                        break
                elif a == b or (((min(a, b), max(a, b)) in red) != (op == "M")):
                    break
            else:
                if visit(depth + 1, tuple(env[i] for i in live[depth + 1])):
                    return True
        return False

    try:
        return visit(0, ())
    finally:
        visit.cache_clear()


def export_proof(rows):
    # Drop everything not used by the final derivation.
    needed = {len(rows) - 1}
    for i in range(len(rows) - 1, -1, -1):
        poll()
        if i in needed and rows[i][0] == "R":
            needed.update(rows[i][1:])
    proof, index = [], {}
    for i, row in enumerate(rows):
        poll()
        if i in needed:
            index[i] = len(proof)
            proof.append(["R"] + [index[j] for j in row[1:]]
                         if row[0] == "R" else list(row))
    return proof


def verify_proof(proof, k, ell, n):
    derived = []
    for row in proof:
        poll()
        kind = row[0]
        if kind == "R":
            require(len(row) >= 2, "Missing resolution parent")
            for j in row[1:]:
                poll()
                require(0 <= j < len(derived), "Invalid proof reference")
            clause = set(derived[row[1]])
            for j in row[2:]:
                poll()
                rhs = derived[j]
                pivots = [x for x in rhs if -x in clause]
                require(len(pivots) == 1, "Invalid resolution step")
                x = pivots[0]
                clause.update(rhs)
                clause.remove(x)
                clause.remove(-x)
        else:
            t = row[1:]
            require(kind in ("M", "A") and len(t) == (k if kind == "M" else ell)
                    and t == sorted(set(t)) and 1 <= t[0] and t[-1] <= n,
                    "Axiom is not an increasing in-domain injection")
            _, edges = reference_pattern(kind, t)
            sign = -1 if kind == "M" else 1
            clause = {sign * (min(a, b) * (n + 1) + max(a, b)) for a, b in edges}
        derived.append(clause)
    require(derived and not derived[-1], "Proof does not end in a contradiction")


def checked_witness(db, model):
    k, ell, n = db.k, db.ell, db.n
    f = prediction(k, ell)
    require(k >= 3 and ell >= 2 and 2 * (f - 1) < (2 * k - 1) * (ell - 1) <= 2 * f,
            "Invalid domain or prediction")
    w = {"k": k, "ell": ell, "N": n, "F": f}
    if model is not None:
        require(n == f, "Avoiding colouring at a non-refuting endpoint")
        pairs = []
        for a in range(1, n + 1):
            poll()
            for b in range(a + 1, n + 1):
                value = model[db.var[a][b]]
                require(value in (-1, 1), "Incomplete colouring")
                if value == 1:
                    pairs.append([a, b])
        w.update(red_pairs=pairs, all_other_pairs="blue")
        red = set(map(tuple, w["red_pairs"]))
        require(not has_embedding("M", k, n, red), "Red MC in proposed witness")
        require(not has_embedding("A", ell, n, red), "Blue AP in proposed witness")
    else:
        require(n == f - 1, "Unavoidability at a non-refuting endpoint")
        w["proof_format"] = (
            "M/A followed by increasing vertices is the avoidance clause for "
            "that copy (positive means red); R followed by zero-based earlier "
            "row indices resolves those clauses left-to-right on the unique "
            "complementary pair; the final clause is empty."
        )
        w["proof"] = export_proof(db.rows)
        verify_proof(w["proof"], k, ell, n)
    return w


completed = []


def result(status, witness, note):
    return {
        "status": status,
        "checked": ("Decided (k,ell,N):avoidability endpoints, SAT meaning an "
                    "avoiding colouring exists; unlisted endpoints are not counted: "
                    + ("; ".join(completed) if completed else "none")),
        "witness": witness,
        "note": note,
    }


def main():
    global deadline
    cases = []
    for k in range(3, 9):
        for ell in range(2, 9):
            poll()
            f = prediction(k, ell)
            for n in (f - 1, f):
                # Full encoding's literal count plus number of variables:
                # an integer cost estimate, not a deciding heuristic.
                cost = comb(n, 2) + k * comb(n, k) + (ell - 1) * comb(n, ell)
                cases.append((cost, n, k, ell))
    cases.sort()
    skip = set()
    for seconds in (2, 10, 50, 825):
        for case in cases:
            now = time.monotonic()
            if now >= SEARCH_END:
                break
            if case in skip:
                continue
            _, n, k, ell = case
            deadline = min(now + seconds, SEARCH_END)
            try:
                db, model = solve(k, ell, n)
            except Timeout:
                continue
            except Capacity:
                skip.add(case)
                continue

            sat = model is not None
            record = f"({k},{ell},{n}):{'SAT' if sat else 'UNSAT'}"
            if sat == (n == prediction(k, ell)):
                deadline = VERIFY_END
                witness = checked_witness(db, model)
                completed.append(record)
                note = ("The verified colouring avoids both required copies at F."
                        if sat else
                        "The verified resolution proof rules out every avoiding colouring at F minus one.")
                return result("counterexample", witness, note)
            completed.append(record)
            skip.add(case)
    return result("none_found", None, "No decided endpoint refuted the prediction.")


if __name__ == "__main__":
    try:
        answer = main()
    except Timeout:
        answer = result("error", None, "The deadline prevented independent verification.")
    except Exception as exc:
        answer = result("error", None, f"Computation failed with {type(exc).__name__}: {exc}.")
    print(json.dumps(answer, separators=(",", ":")))
```
