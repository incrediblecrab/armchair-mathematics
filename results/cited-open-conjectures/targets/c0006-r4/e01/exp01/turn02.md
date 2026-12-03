```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pysat.solvers import Solver

def certify(k, ell, n):
    q = ell - 1
    a, b = 2*q, n - 2*q
    U = (*range(a), *range(b, n))
    free = list(combinations(U, 2))
    nv = len(free)
    bit = [[0]*n for _ in range(n)]
    for h, (i, j) in enumerate(free):
        bit[i][j] = 1 << h

    mc = [(h, h+1) for h in range(k-1)] + [(0, k-1)]
    order = [h//2 if h % 2 == 0 else ell-1-h//2 for h in range(ell)]
    ap = [tuple(sorted(e)) for e in zip(order, order[1:])]

    def project(v, red):
        mask = 0
        for h, t in (mc if red else ap):
            i, j = v[h], v[t]
            z = bit[i][j]
            if not z and (j-i < q) == red:
                return None
            mask |= z
        return mask

    # A subset of actual MC witnesses suffices for a refutation.
    pools = {True: {}, False: {}}
    for size in range(6):
        for s in combinations(U, size):
            L = tuple(i for i in s if i < a)
            R = s[len(L):]
            lo = max(a, L[-1]+q) if L else a
            M = tuple(lo+d*q for d in range(k-size))
            if M[-1] >= b or (R and M[-1]+q > R[0]):
                continue
            v = L + M + R
            mask = project(v, True)
            assert mask is not None
            pools[True].setdefault(mask, v)

    # Independent AP generator: direct ordered injections, no staircase DP.
    for v in combinations(range(n), ell):
        mask = project(v, False)
        if mask is not None:
            pools[False].setdefault(mask, v)

    def digits(mask):
        while mask:
            z = mask & -mask
            yield z.bit_length()
            mask ^= z

    records = []
    for red, pool in pools.items():
        for mask, v in sorted(pool.items()):
            sub = mask
            while sub:
                sub = (sub-1) & mask
                if sub in pool:
                    break
            else:
                clause = tuple(h if red else -h for h in digits(mask))
                records.append((clause, red, v))

    # Obtain a smaller set of concrete witnesses, then discard this solver.
    with Solver(name="g4") as s:
        active = []
        for h, (clause, _, _) in enumerate(records, nv+1):
            s.add_clause([-h, *clause])
            active.append(h)
        for _ in range(3):
            assert s.solve(assumptions=active) is False
            new = sorted(s.get_core())
            if new == active:
                break
            active = new
    core = [records[h-nv-1] for h in active]

    # Rebuild each core clause directly from its ordered vertex tuple.
    clauses = []
    for clause, red, v in core:
        assert len(v) == (k if red else ell)
        assert tuple(sorted(set(v))) == v and 0 <= v[0] <= v[-1] < n
        mask = project(v, red)
        assert mask is not None
        assert clause == tuple(h if red else -h for h in digits(mask))
        clauses.append(clause)

    with Solver(name="g4", bootstrap_with=clauses, with_proof=True) as s:
        assert s.solve() is False
        trace = s.get_proof()

    # Independent integer-mask checker for reverse unit propagation (RUP).
    def pack(c):
        p = m = 0
        for lit in c:
            assert 0 < abs(lit) <= nv
            z = 1 << (abs(lit)-1)
            if lit > 0:
                p |= z
            else:
                m |= z
        return p, m

    db = [pack(c) for c in clauses]
    def rup(p, m):
        T, F = m, p
        if T & F:
            return True
        while True:
            before = T | F
            for pos, neg in db:
                if pos & T or neg & F:
                    continue
                left = (pos | neg) & ~(T | F)
                if not left:
                    return True
                if not left & (left-1):
                    if left & pos:
                        T |= left
                    else:
                        F |= left
            if (T | F) == before:
                return False

    additions = 0
    for line in trace:
        fields = line.split()
        if not fields or fields[0] == "d":
            continue
        vals = list(map(int, fields))
        assert vals[-1] == 0
        p, m = pack(vals[:-1])
        assert rup(p, m), ("non-RUP step", line)
        if not p & m:
            db.append((p, m))
        additions += 1
    assert rup(0, 0), "empty clause not derived"
    by_type = Counter("MC" if red else "AP" for _, red, _ in core)
    witnesses = [(red, tuple(i+1 for i in v)) for _, red, v in core]
    print((k, ell, n), "restricted UNSAT; empty clause independently checked;",
          "witness core", dict(by_type), "RUP additions", additions,
          "core SHA256", sha256(repr(witnesses).encode()).hexdigest(), flush=True)

certify(10, 4, 29)
certify(8, 6, 38)
```
