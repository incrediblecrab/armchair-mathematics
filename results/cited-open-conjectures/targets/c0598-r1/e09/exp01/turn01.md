```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import defaultdict
from hashlib import sha256
from pysat.solvers import Glucose4

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def seed(m):
    A = [0] * 10
    def edge(i, j):
        A[i] |= 1 << j
        A[j] |= 1 << i
    for i in range(5):
        edge(i, i + 1)
    for i in range(4):
        edge(i, 6 + i)
        edge(5, 6 + i)
    for k, (i, j) in enumerate(combinations(range(6, 10), 2)):
        if m >> k & 1:
            edge(i, j)
    return A

roots = [((0, 1, 2, 3), 5)] + [
    (tuple(j for j in range(5) if j != i), 6 + i) for i in range(4)
]

def signature(A, V):
    return sum(1 << k for k, (i, j) in enumerate(combinations(V, 2))
               if A[i] >> j & 1)

# Classify all labelled P7s by the diagram remaining after deleting one
# or two designated vertices. The two deleted labels are always distinct.
patterns = {h: defaultdict(set) for h in (5, 6)}
for p in permutations(range(7)):
    if p[0] > p[-1]:
        continue
    A = [0] * 7
    for i, j in zip(p, p[1:]):
        A[i] |= 1 << j
        A[j] |= 1 << i
    for h in patterns:
        z = (1 << h) - 1
        key = signature(A, range(h))
        patterns[h][key].add((A[h] & z,) if h == 6 else
                             (A[5] & z, A[6] & z, A[5] >> 6 & 1))

U = (1 << 1024) - 1
has = [sum(1 << t for t in range(1024) if t >> i & 1) for i in range(10)]
avoid = [U]
for d in range(1, 1024):
    b = d & -d
    avoid.append(avoid[d ^ b] & ~has[b.bit_length() - 1])

@lru_cache(None)
def classes(V):
    g = [U]
    for v in V:
        g = [x & ~has[v] for x in g] + [x & has[v] for x in g]
    return g

def diagrams(A):
    T = U
    for V in combinations(range(10), 6):
        g = classes(V)
        for (x,) in patterns[6][signature(A, V)]:
            T &= ~g[x]
    L = [[T] * 1024 for _ in range(2)]
    for V in combinations(range(10), 5):
        g = classes(V)
        bad = defaultdict(int)
        for x, y, e in patterns[5][signature(A, V)]:
            bad[e, x] |= g[y]
        for (e, x), banned in bad.items():
            for a in bits(T & g[x]):
                L[e][a] &= ~banned
    return T, L

def extend(A, a):
    n = len(A)
    return [v | (((a >> i) & 1) << n) for i, v in enumerate(A)] + [a]

def path7(A):
    def dfs(v, free, length):
        if length == 7:
            return True
        return any(dfs(w, free & ~A[v] & ~(1 << w), length + 1)
                   for w in bits(A[v] & free))
    return any(dfs(v, ((1 << len(A)) - 1) ^ (1 << v), 1)
               for v in range(len(A)))

def base_game(A, T, L, live):
    rows = list(combinations_with_replacement(range(10), 4))
    index = {p: i for i, c in enumerate(rows) for p in set(permutations(c))}
    closed = [v | (1 << i) for i, v in enumerate(A)]
    steps = [list(bits(b)) for b in closed]
    moves = [{index[p] for p in product(*(steps[i] for i in c))} for c in rows]
    distinct_edges = [(A[i] | ((has[i] & T) << 10)) for i in range(10)]
    distinct_edges += [a | (L[1][a] << 10) for a in range(1024)]
    safe = []
    for c in rows:
        d = sum(1 << i for i in set(c))
        covered = closed[c[0]] | closed[c[1]] | closed[c[2]] | closed[c[3]]
        safe.append((1023 & ~covered) | ((live & avoid[d]) << 10))
    @lru_cache(None)
    def pre(s):
        ans = s  # Equality: a pass needs no second vertex, edge, or twin.
        for q in bits(s):
            ans |= distinct_edges[q]  # Includes admissible DISTINCT same-type moves.
        return ans
    S = safe
    hist = [sum(s.bit_count() for s in S)]
    while True:
        P = [pre(s) for s in S]
        N = []
        for s, M in zip(S, moves):
            for d in M:
                s &= P[d]
                if not s:
                    break
            N.append(s)
        if N == S:
            break
        S = N
        hist.append(sum(s.bit_count() for s in S))
    pre.cache_clear()
    return hist, [int(bool(S[index[c]] & (1 << r))) for c, r in roots]

# Independent DRUP checker. Ignore deletions: retaining proved clauses
# preserves RUP. No SAT solver is used for any proof-step check.
def verify(cnf, proof):
    watch = defaultdict(list)
    units = []
    empty = False
    def add(c):
        nonlocal empty
        c = list(dict.fromkeys(c))
        if not c:
            empty = True
        elif len(c) == 1:
            units.append(c[0])
        else:
            watch[c[0]].append(c)
            watch[c[1]].append(c)
    def conflict(c):
        if empty:
            return True
        todo = units + [-x for x in c]
        seen = set()
        while todo:
            x = todo.pop()
            if -x in seen:
                return True
            if x in seen:
                continue
            seen.add(x)
            W = watch[-x]
            i = 0
            while i < len(W):
                f = W[i]
                if f[1] == -x:
                    f[0], f[1] = f[1], f[0]
                assert f[0] == -x
                if f[1] not in seen:
                    k = next((k for k in range(2, len(f)) if -f[k] not in seen), None)
                    if k is not None:
                        f[0], f[k] = f[k], f[0]
                        watch[f[0]].append(f)
                        W[i] = W[-1]
                        W.pop()
                        continue
                    if -f[1] in seen:
                        return True
                    todo.append(f[1])
                i += 1
        return False
    for c in cnf:
        add(c)
    count = 0
    for line in list(proof) + ["0"]:
        if line.startswith("d"):
            continue
        v = list(map(int, line.split()))
        assert v[-1] == 0
        c = v[:-1]
        assert conflict(c), ("non-RUP", count, c)
        add(c)
        count += 1
        if not c:
            return count
    raise AssertionError("no refutation")

def run(m):
    H = seed(m)
    assert not path7(H)
    T, L = diagrams(H)
    assert all(bool(T >> a & 1) == (not path7(extend(H, a))) for a in range(1024))
    types = list(bits(T))
    # Independent DFS checks of both edge choices, including repeated types.
    for i, a in enumerate(types):
        for b in (a, types[(37*i + 19) % len(types)]):
            for e in (0, 1):
                assert bool(L[e][a] >> b & 1) == (not path7(extend(extend(H, a), b | (e << 10))))
    both = [x | y for x, y in zip(*L)]

    @lru_cache(None)
    def demands(a):
        B = H if a is None else extend(H, a)
        n = len(B)
        full = (1 << n) - 1
        closed = [v | (1 << i) for i, v in enumerate(B)]
        cover = [0]
        for d in range(1, full + 1):
            b = d & -d
            cover.append(cover[d ^ b] | closed[b.bit_length() - 1])
        def outside(d):
            allowed = T if a is None else (L[0][a] if d & 1024 else both[a])
            return allowed & avoid[d & 1023]
        F = set()
        # A winning host also permits safe initial placement after every
        # named cop placement. Repeated positions are unnecessary for this
        # clause family, because extending the support only removes replies.
        for c in combinations(range(n), 4):
            d = sum(1 << v for v in c)
            if cover[d] == full:
                F.add(outside(d))
        # One necessary response clause per required state and simultaneous
        # named move. If a named safe response exists, no type is forced.
        for c, r in roots:
            D = {0}
            for i in c:
                D = {d | (1 << j) for d in D for j in bits(closed[i])}
            for d in D:
                if not (closed[r] & ~cover[d]):  # closed[r] includes the actual pass
                    F.add(outside(d) & has[r])
        return tuple(sorted((f for f in F if a is None or not (f >> a & 1)),
                            key=lambda f: (f.bit_count(), f)))

    clauses = set()
    def clause(a, f):
        return (() if a is None else (-a-1,)) + tuple(t+1 for t in bits(f))

    # First propagate guarded demands on the optimistic domain. Record the
    # actual clause causing each exclusion, not the exclusion as an axiom.
    live = T
    levels = []
    while True:
        kill = 0
        for a in bits(live):
            f = next((f for f in demands(a) if not f & live), None)
            if f is not None:
                clauses.add(clause(a, f))
                kill |= 1 << a
        if not kill:
            break
        live &= ~kill
        levels.append(kill.bit_count())
    hist, rootflags = base_game(H, T, L, live)
    if not all(rootflags):
        # If every realized type belongs to live, every real winning state
        # projects into every fixed-point iterate. Hence some missing type
        # must exist. This clause has a finite game-elimination justification.
        clauses.add(clause(None, T & ~live))
    print("mask", m, "single types", T.bit_count(), "exclusion waves", levels,
          "live", live.bit_count(), "base state counts", hist, "five roots", rootflags, flush=True)

    # Demand generation: shared X_t means at least one actual outside vertex
    # has type t. Choosing a real anchor of each realized type satisfies its
    # guard. Two different realized types have an actual edge or nonedge;
    # no pair clause ever requires two vertices of one type.
    rounds = 0
    with Glucose4(bootstrap_with=sorted(clauses)) as s:
        while s.solve():
            X = sum(1 << (x-1) for x in s.get_model() if x > 0) & T
            new = set()
            for a in [None, *bits(X)]:
                for f in demands(a):
                    if not f & X:
                        new.add(clause(a, f))
                if a is not None:
                    for b in bits((X & ~both[a]) >> (a+1)):
                        new.add((-a-1, -(b+a+1)-1))
            if not new:
                print("one-ply anchored relaxation SAT; audit gap, not a graph:",
                      list(bits(X)), "rounds", rounds, "clauses", len(clauses), flush=True)
                demands.cache_clear()
                return
            assert not new & clauses
            for c in sorted(new):
                s.add_clause(c)
            clauses.update(new)
            rounds += 1
    cnf = sorted(clauses)
    with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof() or []
    checked = verify(cnf, proof)
    serial = "\n".join(" ".join(map(str, (*c, 0))) for c in cnf)
    print("UNSAT", "rounds", rounds, "clauses", len(cnf), "checked RUP additions", checked,
          "CNF sha256", sha256(serial.encode()).hexdigest(), flush=True)
    demands.cache_clear()

for mask in (31, 55, 62, 63):
    run(mask)
```
