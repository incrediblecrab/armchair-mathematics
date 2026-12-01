```python
from time import monotonic

START = monotonic()
SEARCH_END = START + 850
VERIFY_END = START + 880

import json
from functools import lru_cache


class TimeUp(Exception):
    pass


def poll(deadline):
    if monotonic() >= deadline:
        raise TimeUp


def predicted(k, ell):
    if k < 1 or ell < 3:
        raise ValueError("parameters outside the conjecture")
    return k * ell - k + (1 if k % 2 else 3 - ell)


class Solver:
    """Exact unit propagation and backtracking, branching only on edge colours."""

    def __init__(self, deadline):
        self.deadline = deadline
        self.nvars = 0
        self.units = []
        self.due = {}

    def new(self):
        self.nvars += 1
        return self.nvars

    def clause(self, a, b=0, c=0):
        # Zero is padding, not a variable. When -a becomes true, inspect b,c.
        if not b:
            self.units.append(a)
            return
        self.due.setdefault(-a, []).append((b, c))
        self.due.setdefault(-b, []).append((a, c))
        if c:
            self.due.setdefault(-c, []).append((a, b))

    def put(self, lit, reason):
        self.value[lit] = 1
        self.value[-lit] = -1
        self.reason[abs(lit)] = reason
        self.trail.append(lit)

    def propagate(self, head):
        # A reason is a bit set of active decisions sufficient for this literal.
        # None means consistent; zero is a genuine, decision-free conflict.
        v, why = self.value, self.reason
        while head < len(self.trail):
            poll(self.deadline)
            x = self.trail[head]
            head += 1
            base = why[abs(x)]
            for a, b in self.due.get(x, ()):
                poll(self.deadline)
                if v[a] == 1 or v[b] == 1:
                    continue
                if v[a] == -1:
                    deps = base | why[abs(a)]
                    if v[b] == -1:
                        return deps | why[abs(b)]
                    self.put(b, deps)
                elif v[b] == -1:
                    self.put(a, base | why[abs(b)])
        return None

    def visit(self, head, pos, bit):
        poll(self.deadline)
        conflict = self.propagate(head)
        if conflict is not None:
            return conflict

        while pos < len(self.order) and self.value[self.order[pos]] != 0:
            poll(self.deadline)
            pos += 1
        if pos == len(self.order):
            # With edges fixed, the remaining clauses are Horn in the auxiliary
            # variables. After propagation, setting every unset auxiliary false
            # satisfies them: otherwise there was a conflict or a forced head.
            return -1

        mark = len(self.trail)
        x = self.order[pos]
        combined = 0
        for lit in (x, -x):
            poll(self.deadline)
            self.put(lit, bit)
            conflict = self.visit(mark, pos + 1, bit << 1)
            if conflict == -1:
                return -1
            while len(self.trail) > mark:
                poll(self.deadline)
                u = self.trail.pop()
                self.value[u] = self.value[-u] = 0
            if not (conflict & bit):
                return conflict  # The contradiction did not use this decision.
            combined |= conflict
        return combined & ~bit  # Both signs failed under these prior decisions.

    def solve(self, edge_count):
        # Positive and negative Python indices occupy disjoint slots.
        self.value = [0] * (2 * self.nvars + 1)
        self.value[0] = -1
        self.reason = [0] * (self.nvars + 1)
        self.trail = []
        for u in self.units:
            poll(self.deadline)
            if self.value[u] == -1:
                return False
            if self.value[u] == 0:
                self.put(u, 0)

        ranked = []
        for x in range(1, edge_count + 1):
            poll(self.deadline)
            p, q = len(self.due.get(x, ())), len(self.due.get(-x, ()))
            ranked.append((-(p + q), x if p >= q else -x))
        self.order = [lit for _, lit in sorted(ranked)]  # At most 496 edges.
        result = self.visit(0, 0, 1)
        if result not in (-1, 0):
            raise RuntimeError("root conflict depends on an inactive decision")
        return result == -1


def search_case(k, ell, n, deadline):
    if n != predicted(k, ell) or n < max(2 * k, ell):
        raise ValueError("invalid search instance")
    sat = Solver(deadline)
    edge = [[0] * n for _ in range(n)]
    pairs = []
    for i in range(n):
        poll(deadline)
        for j in range(i + 1, n):
            poll(deadline)
            edge[i][j] = edge[j][i] = sat.new()  # Positive means red.
            pairs.append((i, j))

    if k > 1:
        # All-blue boundary edges give an MP, so an avoiding colouring has
        # some red boundary edge. Rotate it to {0,1}; do not fix a pattern cut.
        sat.clause(edge[0][1])

    # R(d,i,t): a nested red d-matching in the clockwise interval beginning
    # at i of length 2*d+t. Only 0 <= t <= n-2*k can feed the final layer.
    # A matching either omits an endpoint, or uses both as its outer pair.
    # Implications suffice: actual occurrences force their states, and the
    # actual occurrence indicators themselves are a valid auxiliary assignment.
    prev = None
    for d in range(1, k + 1):
        poll(deadline)
        layer = []
        for t in range(n - 2 * k + 1):
            poll(deadline)
            row = []
            for i in range(n):
                poll(deadline)
                u = sat.new()
                row.append(u)
                ip = (i + 1) % n
                outer = edge[i][(i + 2 * d + t - 1) % n]
                if d == 1:
                    sat.clause(-outer, u)
                else:
                    sat.clause(-outer, -prev[t][ip], u)
                if t:
                    sat.clause(-layer[t - 1][i], u)
                    sat.clause(-layer[t - 1][ip], u)
            layer.append(row)
        prev = layer
    for u in prev[-1]:
        poll(deadline)
        sat.clause(-u)

    # Strict order reading: the first vertex s is free, vertices may be
    # skipped, and all offsets lie in one turn. There is NO closing blue edge.
    # prev[i] represents a blue path from s ending at offset i. At each depth
    # omit endpoints that leave too few vertices to finish an ell-vertex path.
    for s in range(n):
        poll(deadline)
        prev = [0] * n
        for i in range(1, n - ell + 2):
            poll(deadline)
            prev[i] = -edge[s][(s + i) % n]
        for d in range(3, ell + 1):
            poll(deadline)
            nxt = [0] * n
            for j in range(d - 1, n - ell + d):
                poll(deadline)
                u = sat.new() if d < ell else 0
                nxt[j] = u
                for i in range(d - 2, j):
                    poll(deadline)
                    # A final extension is forbidden, rather than propagated.
                    sat.clause(-prev[i], edge[(s + i) % n][(s + j) % n], u)
            prev = nxt

    if not sat.solve(len(pairs)):
        return None
    red = []
    for x, (i, j) in enumerate(pairs, 1):
        poll(VERIFY_END)
        if sat.value[x] == 0:
            raise RuntimeError("incomplete edge assignment")
        if sat.value[x] == 1:
            red.append([i, j])
    return {"k": k, "ell": ell, "N": n, "red": red}


def verify(w, deadline):
    # Independent definition-level search on the serialized edge convention.
    # No SAT variables, symmetry assumption, or solver recurrence is used.
    k, ell, n = w["k"], w["ell"], w["N"]
    if any(type(x) is not int for x in (k, ell, n)) or k < 1 or ell < 3:
        raise ValueError("out-of-domain witness")
    want = k * (ell - 1) + 1 if k % 2 else (k - 1) * (ell - 1) + 2
    if n != want:
        raise ValueError("wrong witness order")

    red = set()
    for a, b in w["red"]:
        poll(deadline)
        if (type(a) is not int or type(b) is not int or
                not 0 <= a < b < n or (a, b) in red):
            raise ValueError("malformed red edge list")
        red.add((a, b))

    def is_red(a, b):
        a, b = a % n, b % n
        return ((a, b) if a < b else (b, a)) in red

    @lru_cache(maxsize=8192)
    def nested(lo, stop, need):
        poll(deadline)
        if need == 0:
            return True
        # Choose a_1 and b_1 explicitly, then choose everything else strictly
        # between them. The half-open interval never contains a repeated vertex.
        for a in range(lo, stop - 2 * need + 1):
            poll(deadline)
            for b in range(a + 2 * need - 1, stop):
                poll(deadline)
                if is_red(a, b) and nested(a + 1, b, need - 1):
                    return True
        return False

    @lru_cache(maxsize=8192)
    def path(last, stop, remaining):
        poll(deadline)
        if remaining == 0:
            return True
        for v in range(last + 1, stop - remaining + 1):
            poll(deadline)
            if not is_red(last, v) and path(v, stop, remaining - 1):
                return True
        return False

    for first in range(n):
        poll(deadline)
        if nested(first, first + n, k):
            raise ValueError("independent check found a red nested matching")
        if path(first, first + n, ell - 1):
            raise ValueError("independent check found a blue monotone path")


def cost(case):
    k, ell, n = case
    # Cheapest first by estimated free edge count, then by encoding size.
    # For k=1 all colours are forced by the red prohibition.
    width = n - ell + 1
    clauses = (n * k * (3 * (n - 2 * k + 1) - 2) + n
               + n * (ell - 2) * width * (width + 1) // 2 + int(k > 1))
    return (0 if k == 1 else n * (n - 1) // 2, clauses, k, ell)


def main():
    unsat, unfinished, verified = [], [], []
    active = witness = None
    status = "none_found"
    note = "Only the proposed upper bound needs testing because the lower bound is proved throughout the domain."
    try:
        # No finite range of upper-bound checks is specified. Include the
        # suggested rectangle and nearby cases, bounding N and thus SAT space.
        cases = []
        for k in range(1, 8):
            for ell in range(3, 9):
                poll(SEARCH_END)
                n = predicted(k, ell)
                if n <= 32:
                    cases.append((k, ell, n))
        cases.sort(key=cost)

        for idx, case in enumerate(cases):
            now = monotonic()
            if now >= SEARCH_END:
                break
            active = case
            # Wall-clock arithmetic only schedules work; it never decides SAT.
            deadline = now + (SEARCH_END - now) / (len(cases) - idx)
            try:
                candidate = search_case(*case, deadline)
            except TimeUp:
                unfinished.append(case)
                active = None
                continue
            if candidate is None:
                unsat.append(case)
            else:
                verify(candidate, VERIFY_END)
                verified.append(case)
                witness = candidate
                status = "counterexample"
                note = "Vertices 0 through N-1 are clockwise and all pairs not listed in red are blue."
                active = None
                break
            active = None
    except Exception as exc:
        if active is not None:
            unfinished.append(active)
        status, witness = "error", None
        detail = str(exc) or type(exc).__name__
        note = "Search stopped without reporting an unverified result: " + detail.rstrip(".") + "."

    def triples(xs):
        return ", ".join("(%d,%d,%d)" % x for x in xs) or "none"

    checked = ("Triples (k,ell,N) at the predicted N only; proved UNSAT: "
               + triples(unsat) + "; independently verified SAT: " + triples(verified)
               + "; started without a conclusion: " + triples(unfinished)
               + "; no other triples counted.")
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
