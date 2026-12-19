```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

def search(n, overlap, seconds):
    V = range(n)
    z = 0
    zout = set(range(1, 4))
    zin = set(range(1, overlap + 1)) | set(range(4, 7 - overlap))
    assert len(zin) == len(zout) == 3 and len(zin & zout) == overlap

    cnf = [[1]]
    top = 1

    def var():
        nonlocal top
        top += 1
        return top

    def add(*xs):
        s = set(xs)
        if 1 in s or any(-v in s for v in s):
            return
        s.discard(-1)
        cnf.append(sorted(s, key=abs))

    E = {}
    for i in V:
        for j in V:
            if i == j:
                x = -1
            elif i == z:
                x = 1 if j in zout else -1
            elif j == z:
                x = 1 if i in zin else -1
            else:
                x = var()
            E[i, j] = x

    def at_least(xs, k, guard=1):
        for c in combinations(xs, len(xs) - k + 1):
            add(-guard, *c)

    def degrees(xs):
        high = var()
        at_least(xs, 3)
        at_least(xs, 4, high)
        for c in combinations(xs, 4):
            add(high, *(-v for v in c))
        return high

    ho, hi = {}, {}
    for i in range(1, n):
        ho[i] = degrees([E[i, j] for j in V if i != j])
        hi[i] = degrees([E[j, i] for j in V if i != j])
        add(ho[i], hi[i])

    # Pick a lexicographic minimum under root-contact-preserving relabelings.
    for a, b in combinations(range(1, n), 2):
        if (a in zin, a in zout) != (b in zin, b in zout):
            continue
        def p(i):
            return b if i == a else a if i == b else i
        word = [(d[i], d[p(i)]) for i in range(1, n) for d in (ho, hi)]
        word += [(E[i, j], E[p(i), p(j)]) for i in V for j in V]
        prefix = 1
        for x, y in word:
            if x == y:
                continue
            add(-prefix, -x, y)
            q = var()
            add(-prefix, x, y, q)
            add(-prefix, -x, -y, q)
            prefix = q

    # Singleton shores are already covered by minimum degrees.
    for S in combinations(V, 2):
        rest = set(V).difference(S)
        for size in range(2, len(rest) - 1):
            for U in combinations(sorted(rest), size):
                W = rest.difference(U)
                add(*(E[i, j] for i in U for j in W))

    # Each present heavy arc gets its own partition, but the adjacency
    # variables used by every partition are those of the same completed H.
    for u in range(1, n):
        for v in range(1, n):
            if u == v:
                continue
            active = var()
            add(-E[u, v], -ho[u], -hi[v], active)
            U, W = {u: 1, v: -active}, {u: -1, v: active}
            separators = []
            for i in V:
                if i in (u, v):
                    continue
                U[i] = var()
                if i == z:
                    W[i] = -U[i]
                else:
                    W[i] = var()
                    s = var()
                    separators.append(s)
                    add(-U[i], -W[i])
                    add(U[i], W[i], s)
            for c in combinations(separators, 3):
                add(*(-x for x in c))
            add(-active, *(U[i] for i in V if i not in (u, v)))
            add(-active, *(W[i] for i in V if i not in (u, v)))
            for i in V:
                for j in V:
                    if i != j and (i, j) != (u, v):
                        add(-U[i], -W[j], -E[i, j])

            # Short bypasses give redundant clauses with no shore variables.
            mids = [i for i in range(1, n) if i not in (u, v)]
            add(-active, -E[u, z], -E[z, v])
            for c in combinations(mids, 3):
                add(-active, *(-E[u, i] for i in c), *(-E[i, v] for i in c))

    with Glucose4(bootstrap_with=cnf) as sat:
        timer = Timer(seconds, sat.interrupt)
        timer.daemon = True
        t = monotonic()
        timer.start()
        try:
            ans = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("n,overlap", (n, overlap),
              {None: "UNRESOLVED", False: "UNSAT", True: "SAT"}[ans],
              "conflicts", sat.accum_stats()["conflicts"],
              "seconds", round(monotonic() - t, 2), flush=True)
        if ans:
            pos = {x for x in sat.get_model() if x > 0}
            return [sum(1 << j for j in V if E[i, j] in pos) for i in V]

def certify(rows):
    n = len(rows)
    m = n - 1
    D = [0] * (2 * m)
    for u in range(1, n):
        i = u - 1
        for v in range(1, n):
            j = v - 1
            if rows[u] >> v & 1:
                D[i] |= 1 << j
                D[m + j] |= 1 << (m + i)
        if rows[u] & 1:
            D[i] |= 1 << (m + i)
        if rows[0] >> u & 1:
            D[m + i] |= 1 << i

    def reach(G, u, S, removed=None):
        seen = {u}
        todo = [u]
        while todo:
            x = todo.pop()
            for y in range(len(G)):
                if y not in seen and y not in S and (x, y) != removed and G[x] >> y & 1:
                    seen.add(y)
                    todo.append(y)
        return seen

    def deletions(N):
        return [s for k in range(3) for s in combinations(range(N), k)]

    def check(G, rooted):
        N = len(G)
        SS = deletions(N)
        degrees = [(r.bit_count(), sum(row >> i & 1 for row in G))
                   for i, r in enumerate(G)]
        assert [i for i, d in enumerate(degrees) if d == (3, 3)] == ([0] if rooted else [])
        assert all(not (r >> i & 1) and r >> N == 0 for i, r in enumerate(G))
        for S in SS:
            for u in range(N):
                if u not in S:
                    assert len(reach(G, u, S)) == N - len(S)
        witnesses = []
        for u in range(N):
            for v in range(N):
                if G[u] >> v & 1:
                    heavy = degrees[u][0] > 3 and degrees[v][1] > 3
                    S = next(s for s in SS if u not in s and v not in s
                             and not (rooted and heavy and 0 in s)
                             and v not in reach(G, u, s, (u, v)))
                    witnesses.append(((u, v), S, (u, v)))
        return degrees, len(SS), witnesses

    print("H row masks", rows, "root 0", flush=True)
    check(rows, True)
    deg, count, witnesses = check(D, False)
    print("doubled row masks", D, "degree pairs (out,in)", deg,
          "strong deletion checks", count,
          "(removed arc, deleted vertices, unreachable pair)", witnesses, flush=True)

for n in (8, 9, 10):
    for overlap in range(4):
        rows = search(n, overlap, 17)
        if rows is not None:
            certify(rows)
            raise SystemExit
```
