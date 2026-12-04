```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22, Glucose3

FULL = (1 << 49) - 1

def var(i, j):
    assert 1 <= j - i <= 7
    return 7 * (i % 7) + j - i

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def pair_types(S):
    m = 0
    for i, j in combinations(sorted(S), 2):
        if j - i <= 7:
            m |= 1 << (var(i, j) - 1)
    return m

def positive(m):
    return [t + 1 for t in bits(m)]

def independent(B, n):
    incoming = [
        sum(((B >> (7 * ((r - h) % 7) + h - 1)) & 1) << (h - 1)
            for h in range(1, 8))
        for r in range(7)
    ]
    # Each value packs the cardinality above an n-bit witness.
    dp = {0: 0}
    for v in range(1, n + 1):
        nxt = {}
        gain = (1 << n) + (1 << (v - 1))
        forbidden = incoming[v % 7]
        for mask, value in dp.items():
            skip = (mask << 1) & 127
            if value > nxt.get(skip, -1):
                nxt[skip] = value
            if not (mask & forbidden) and value + gain > nxt.get(skip | 1, -1):
                nxt[skip | 1] = value + gain
        dp = nxt
    size, witness = divmod(max(dp.values()), 1 << n)
    S = tuple(i + 1 for i in bits(witness))
    assert len(S) == size and not (pair_types(S) & B)
    return size, S

def direct_check(B, n):
    V = range(1, n + 1)
    E = {(i, j) for i, j in combinations(V, 2)
         if j - i <= 7 and B & (1 << (var(i, j) - 1))}
    copies = sum((a, d) in E and (b, d) in E and (b, c) in E
                 for a, b, c, d in combinations(V, 4))
    adj = [0] * n
    for i, j in E:
        adj[i - 1] |= 1 << (j - 1)
        adj[j - 1] |= 1 << (i - 1)

    @lru_cache(None)
    def alpha(U):
        if not U:
            return 0
        v = (U & -U).bit_length() - 1
        rest = U ^ (1 << v)
        return max(alpha(rest), 1 + alpha(rest & ~adj[v]))

    return len(E), copies, alpha((1 << n) - 1)

def shrink(S, k):
    return tuple(S[h * (len(S) - 1) // (k - 1)] for h in range(k))

def check_unsat(cnf):
    # Fresh nonincremental proof; check every addition by unit propagation
    # in a different engine. Keeping deleted clauses is sound for RUP.
    with Glucose3(bootstrap_with=cnf, with_proof=True) as prover:
        assert not prover.solve()
        proof = prover.get_proof()
    added = 0
    with Minisat22(bootstrap_with=cnf) as checker:
        for line in list(proof) + ["0"]:
            if line.startswith("d"):
                continue
            row = list(map(int, line.split()))
            assert row[-1] == 0
            clause = row[:-1]
            ok, _ = checker.propagate(assumptions=[-x for x in clause])
            if ok:
                return False, added, clause
            added += 1
            if not clause:
                return True, added, []
            checker.add_clause(clause)
    raise AssertionError("no empty clause")

def test(q):
    start = monotonic()
    n, k = 7 * q + 1, 2 * q + 1
    V = range(1, n + 1)
    paths = sorted({tuple(sorted((-var(a, d), -var(b, d), -var(b, c))))
                    for a, b, c, d in combinations(V, 4) if d - a <= 7})

    spindle = [(2, 3), (2, 6), (3, 6), (4, 5), (4, 7), (5, 7),
               (6, 7), (1, 2), (1, 3), (1, 4), (1, 5)]
    seed = sum(1 << (var(i, j) - 1) for i, j in spindle)
    seedcheck = direct_check(seed, n)
    assert seedcheck[1:] == (0, k) and independent(seed, n)[0] == k
    print("q,N,k =", (q, n, k), "spindle (edges,AP4,alpha) =", seedcheck,
          "distinct path clauses =", len(paths), flush=True)

    # Valid starting cuts: two vertices per block, plus one singleton.
    # The pair of offsets may change at the singleton.
    cuts = {}
    pairs = list(combinations(range(1, 8), 2))
    for t in range(q + 1):
        p = 7 * t + 1
        for L in pairs:
            left = [7 * b + i for b in range(t) for i in L]
            for R in pairs:
                S = tuple(left + [p] + [p + 7 * b + i
                                        for b in range(q - t) for i in R])
                cuts[pair_types(S)] = S
    minimal = {}
    for m in sorted(cuts, key=lambda x: (x.bit_count(), x)):
        if not any((old & m) == old for old in minimal):
            minimal[m] = cuts[m]
    cuts = minimal
    print("initial independent-set clauses =", len(cuts), flush=True)

    models = 0
    with Minisat22(bootstrap_with=paths + [positive(m) for m in cuts]) as solver:
        while solver.solve():
            models += 1
            B = sum(1 << (lit - 1) for lit in solver.get_model() if lit > 0)
            a, S = independent(B, n)
            if a < k:
                exact = direct_check(B, n)
                assert exact[1:] == (0, a)
                rows = ["".join(str((B >> (7*r+h)) & 1) for h in range(7))
                        for r in range(7)]
                print("COUNTEREXAMPLE q,N,k =", (q,n,k),
                      "rows r=0..6, columns span=1..7:", rows,
                      "(edges,AP4,alpha) =", exact, "maximum independent set =", S,
                      flush=True)
                return

            S = shrink(S, k)
            m = pair_types(S)
            # Tighten the cut by finding a witness using fewer pair types.
            for t in tuple(bits(m)):
                if not (m & (1 << t)):
                    continue
                allowed = m ^ (1 << t)
                a2, T = independent(FULL ^ allowed, n)
                if a2 >= k:
                    S = shrink(T, k)
                    m = pair_types(S)
                    assert not (m & ~allowed)
            assert m not in cuts and not (m & B)
            # Each image is a new concrete k-set, not a symmetry assumption.
            for T in (S, tuple(n + 1 - i for i in reversed(S))):
                for shift in range(1 - T[0], n + 1 - T[-1]):
                    W = tuple(i + shift for i in T)
                    w = pair_types(W)
                    if w not in cuts:
                        cuts[w] = W
                        solver.add_clause(positive(w))
            if models % 1000 == 0:
                print("progress", q, models, len(cuts), round(monotonic()-start, 1),
                      flush=True)

    for m, S in cuts.items():
        assert len(set(S)) == k and min(S) >= 1 and max(S) <= n
        assert pair_types(S) == m
    cnf = paths + [positive(m) for m in cuts]
    verdict = check_unsat(cnf)
    print("UNSAT q =", q, "models =", models, "witness clauses =", len(cuts),
          "RUP (verified, additions, failed clause) =", verdict,
          "seconds =", round(monotonic() - start, 2), flush=True)

for q in (3, 4, 5):
    test(q)
```
