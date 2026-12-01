```python
import sys
sys.dont_write_bytecode = True

import time

START = time.monotonic()
SEARCH_END = START + 845
VERIFY_END = START + 880

import json
from threading import Timer


class Limit(Exception):
    pass


def check(deadline):
    if time.monotonic() >= deadline:
        raise Limit("wall-time budget reached")


class Formula:
    def __init__(self, solver, deadline):
        self.solver = solver
        self.deadline = deadline
        self.nvars = 0
        self.units = []
        self.occ = {}
        self.one = self.var()
        self.add(self.one)

    def var(self):
        self.nvars += 1
        return self.nvars

    def add(self, *clause):
        check(self.deadline)
        if self.solver is not None:
            self.solver.add_clause(clause)
        elif len(clause) == 1:
            self.units.append(clause[0])
        else:
            for lit in clause:
                self.occ.setdefault(lit, []).append(clause)

    def exactly(self, xs, k):
        if len(xs) - k < k:
            k = len(xs) - k
            xs = [-x for x in xs]

        # prev[j] means that at least j inputs in the prefix are true.
        t = self.one
        prev = [t] + [-t] * k
        for i, x in enumerate(xs, 1):
            self.add(-prev[k], -x)  # Forbid overflow.
            cur = [t] + [-t] * k
            for j in range(1, min(i, k) + 1):
                y = cur[j] = self.var()
                a, b = prev[j - 1], prev[j]
                # y <=> b or (a and x)
                self.add(-b, y)
                self.add(-a, -x, y)
                self.add(-y, b, a)
                self.add(-y, b, x)
            prev = cur
        self.add(prev[k])

    def solve(self):
        check(self.deadline)
        s = self.solver
        if s is None:
            return self.solve_python()

        # Bound learned-clause storage as well as elapsed time. Each order
        # gets a fresh solver; no learned catalogue survives the order.
        s.conf_budget(min(50000, 120_000_000 // self.nvars))
        alarm = Timer(max(0, self.deadline - time.monotonic()), s.interrupt)
        alarm.daemon = True
        alarm.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            alarm.cancel()
            alarm.join()
        if ans is None:
            raise Limit("SAT budget reached")
        if ans is False:
            return None
        model = s.get_model()
        if model is None:
            raise RuntimeError("SAT solver returned no model after reporting SAT")
        return model

    def solve_python(self):
        # Dependency-free iterative DPLL. Only the input clauses, current
        # assignment and untried siblings on the current DFS path are stored.
        val = [0] * (self.nvars + 1)
        trail, siblings = [], []
        deadline = self.deadline

        def put(lit):
            i = abs(lit)
            sign = 1 if lit > 0 else -1
            if val[i]:
                return val[i] == sign
            val[i] = sign
            trail.append(lit)
            return True

        def propagate(lit):
            for clause in self.occ.get(-lit, ()):
                check(deadline)
                unit = 0
                for q in clause:  # Every clause has at most three literals.
                    z = val[abs(q)] if q > 0 else -val[-q]
                    if z > 0:
                        break
                    if z == 0:
                        if unit:
                            break
                        unit = q
                else:
                    if not unit or not put(unit):
                        return False
            return True

        for lit in self.units:
            check(deadline)
            if not put(lit):
                return None

        head, i = 0, 1
        while True:
            check(deadline)
            while head < len(trail):
                check(deadline)
                lit = trail[head]
                head += 1
                if not propagate(lit):
                    break
            else:
                while i <= self.nvars and val[i]:
                    check(deadline)
                    i += 1
                if i > self.nvars:
                    return trail
                siblings.append((i, len(trail)))
                put(-i)
                i += 1
                continue

            if not siblings:
                return None
            i, mark = siblings.pop()
            while len(trail) > mark:
                check(deadline)
                val[abs(trail.pop())] = 0
            head = mark
            put(i)
            i += 1


def encode(f, r, n):
    def square():
        rows = []
        for i in range(n):
            check(f.deadline)
            rows.append([0 if i == j else f.var() for j in range(n)])
        return rows

    edge, cut, left, right = square(), square(), square(), square()

    # Strict reading: a single good vertex suffices for the conjecture, so
    # every root of the SAME matrix must have a separator. Opposite arcs
    # are independent variables. Menger is applied with the root split.
    #
    # Pad each separator to exactly r-1: deleting more non-root vertices
    # cannot create a return path. Outside the separator, L can be taken
    # as the vertices reachable after leaving the root, and R as the rest.
    # Conversely, the three forbidden arc types below certify separation
    # without requiring that every vertex assigned to L actually be reached.
    for v in range(n):
        check(f.deadline)
        others = [u for u in range(n) if u != v]
        f.exactly([edge[v][u] for u in others], r)
        f.exactly([edge[u][v] for u in others], r)
        f.exactly([cut[v][u] for u in others], r - 1)
        for u in others:
            c, a, b = cut[v][u], left[v][u], right[v][u]
            f.add(c, a, b)
            f.add(-c, -a)
            f.add(-c, -b)
            f.add(-a, -b)
            f.add(-edge[v][u], -b)  # No root -> R.
            f.add(-edge[u][v], -a)  # No L -> root.
            for w in others:
                if w != u:
                    f.add(-edge[u][w], -a, -right[v][w])  # No L -> R.

    # Relabel root 0's partition in the order cut, L, R. Transposition
    # swaps L and R at every root, so we may also take |L_0| <= |R_0|.
    for u in range(1, n):
        f.add(cut[0][u] if u < r else -cut[0][u])
    f.add(left[0][r + 1])  # Both sides have at least two vertices (see run).
    f.add(right[0][r + (n - r) // 2])
    for u in range(r, n - 1):
        f.add(-left[0][u + 1], left[0][u])
        # Within L sort by the arc from 0; within R sort by the arc to 0.
        f.add(-left[0][u + 1], -edge[0][u + 1], edge[0][u])
        f.add(-right[0][u], -edge[u + 1][0], edge[u][0])
    for u in range(1, r - 1):
        # Within the cut sort by the arc from 0.
        f.add(-edge[0][u + 1], edge[0][u])
    return edge, cut


def search_order(native, r, n, deadline, ledger):
    ledger[r, n] = "encoding started but not completed"
    solver = native() if native is not None else None
    try:
        f = Formula(solver, deadline)
        edge, cut = encode(f, r, n)
        ledger[r, n] = "encoded, SAT search not exhausted"
        model = f.solve()
        if model is None:
            ledger[r, n] = "exhaustively ruled out by UNSAT"
            return None
        ledger[r, n] = "SAT model not yet independently certified"
        return edge, cut, model
    finally:
        if solver is not None:
            solver.delete()


def decode(r, n, result):
    edge, cut, model = result
    positive = set()
    for lit in model:
        check(VERIFY_END)
        if lit > 0:
            positive.add(lit)
    matrix, separators = [], []
    for v in range(n):
        check(VERIFY_END)
        matrix.append([int(x in positive) for x in edge[v]])
        separators.append([u for u in range(n) if cut[v][u] in positive])
    return {"r": r, "n": n, "adjacency": matrix, "separators": separators}


def verify(witness, target_r, target_n):
    # Uses only the object that will be printed, not SAT literals or shores.
    r, n = witness["r"], witness["n"]
    if (r, n) != (target_r, target_n) or r not in (4, 5) or n < r + 1:
        raise ValueError("witness outside the requested domain")
    matrix, separators = witness["adjacency"], witness["separators"]
    if len(matrix) != n or len(separators) != n:
        raise ValueError("wrong number of rows or separators")
    incoming = [0] * n
    for u, row in enumerate(matrix):
        check(VERIFY_END)
        if len(row) != n:
            raise ValueError("non-square adjacency matrix")
        outgoing = 0
        for v, bit in enumerate(row):
            check(VERIFY_END)
            if type(bit) is not int or bit not in (0, 1) or (u == v and bit):
                raise ValueError("matrix is not a simple loopless digraph")
            incoming[v] += bit
            outgoing += bit
        if outgoing != r:
            raise ValueError("wrong outdegree")
    if incoming != [r] * n:
        raise ValueError("wrong indegree")

    for v, sep in enumerate(separators):
        check(VERIFY_END)
        if len(sep) > r - 1:
            raise ValueError("oversized separator")
        gone = set()
        for u in sep:
            if type(u) is not int or not 0 <= u < n or u == v or u in gone:
                raise ValueError("invalid separator vertex")
            gone.add(u)

        # Start at the source copy of v. Any arc back to v reaches its
        # sink copy, including a return along the second arc of a 2-cycle.
        stack, seen = [v], {v}
        while stack:
            check(VERIFY_END)
            u = stack.pop()
            for j, arc in enumerate(matrix[u]):
                check(VERIFY_END)
                if not arc or j in gone:
                    continue
                if j == v:
                    raise ValueError("a return path survives a claimed separator")
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        # Thus every cycle through v meets gone away from v; r openly
        # disjoint ones would require r distinct members of gone.


def coverage(ledger):
    parts = []
    for r in (4, 5):
        groups = {}
        for n in range(r + 1, 61):
            groups.setdefault(ledger[r, n], []).append(n)
        entries = []
        for label, ns in groups.items():
            spans = []
            for n in ns:
                if spans and n == spans[-1][1] + 1:
                    spans[-1][1] = n
                else:
                    spans.append([n, n])
            orders = ",".join(str(a) if a == b else f"{a}-{b}" for a, b in spans)
            entries.append(f"{label}: n={orders}")
        parts.append(f"r={r} [" + "; ".join(entries) + "]")
    return "; ".join(parts)


def run():
    ledger = {(r, n): "not started" for r in (4, 5) for n in range(r + 1, 61)}
    witness = None
    status = "none_found"
    note = "No counterexample was certified; unfinished searches do not rule out their orders."
    try:
        try:
            from pysat.solvers import Minisat22 as native
        except ImportError:
            native = None

        jobs = []
        for r, n in ledger:
            # With r-1 deleted, the root still has an out-neighbour in L
            # and an in-neighbour in R. Every L vertex needs an out-neighbour
            # in L, and every R vertex an in-neighbour in R. No loops, so
            # both sides have size >= 2, requiring n >= 1+(r-1)+2+2.
            if n < r + 4:
                ledger[r, n] = "exhaustively ruled out by separator side sizes"
            else:
                jobs.append((r, n))

        # Small orders first; break ties by the smaller row-choice space.
        jobs.sort(key=lambda p: (p[1], min(p[0], p[1] - 1 - p[0]), p[0]))
        for i, (r, n) in enumerate(jobs):
            now = time.monotonic()
            if now >= SEARCH_END:
                break
            # Reserve a share for every later order instead of spending the
            # whole run on the first hard UNSAT instance.
            deadline = now + (SEARCH_END - now) / (len(jobs) - i)
            try:
                result = search_order(native, r, n, deadline, ledger)
            except Limit:
                continue
            if result is not None:
                candidate = decode(r, n, result)
                verify(candidate, r, n)
                ledger[r, n] = "independently verified counterexample"
                witness = candidate
                status = "counterexample"
                note = "Deletion of each reported separator independently blocks every return to its root."
                break
    except Exception as exc:
        status, witness = "error", None
        note = f"The search stopped with {type(exc).__name__}: {str(exc).rstrip('.')}."

    print(json.dumps({"status": status, "checked": coverage(ledger),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    run()
```
