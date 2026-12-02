```python
from functools import lru_cache
from itertools import combinations
from time import monotonic
from hashlib import sha256
from pysat.solvers import Glucose3, Minisat22

def experiment(k, n, p):
    start = monotonic()
    V = range(1, n + 1)
    first = range(1, p + 1)
    clauses = {}

    def var(i, j):
        assert 1 <= i < j <= n
        return (i % p) * (n - 1) + j - i  # positive means red

    def clause(red, v):
        assert len(v) == (k if red else 6) and all(a < b for a, b in zip(v, v[1:]))
        if red:
            edges = list(zip(v, v[1:])) + [(v[0], v[-1])]
            return tuple(sorted({-var(i, j) for i, j in edges}))
        a, b, c, d, e, f = v
        return tuple(sorted({var(i, j) for i, j in ((a,f),(b,f),(b,e),(c,e),(c,d))}))

    with Minisat22() as sat:
        def add(red, v):
            C = clause(red, v)
            if C not in clauses:
                clauses[C] = (red, v)
                sat.add_clause(C)

        # Concrete cycles: all but one successive gap equal a.
        # Concrete alternating paths: five edge spans in arithmetic progression.
        for i in first:
            for a in range(1, (n-i-1)//(k-2) + 1):
                for b in range(1, n-i-(k-2)*a + 1):
                    for t in range(k-1):
                        v = [i]
                        for h in range(k-1):
                            v.append(v[-1] + (b if h == t else a))
                        add(True, tuple(v))
            for s in range(1, (n-i-1)//4 + 1):
                for f in range(i+4*s+1, n+1):
                    add(False, (i,i+s,i+2*s,f-2*s,f-s,f))

        seed = len(clauses)
        rounds = 0
        while monotonic() - start < 52:
            sat.conf_budget(20000)
            res = sat.solve_limited()
            if res is None:
                continue
            if not res:
                break
            rounds += 1
            old = len(clauses)
            positive = {x for x in sat.get_model() if x > 0}
            R = [[False]*(n+1) for _ in range(n+1)]
            for i, j in combinations(V, 2):
                R[i][j] = var(i, j) in positive

            # Any witness translates by a multiple of p to start in [1,p].
            for i in first:
                reach = {i: (i,)}
                for h in range(k-1):
                    nxt = {}
                    for a, path in reach.items():
                        for b in range(a+1, n+1):
                            if R[a][b] and b not in nxt:
                                nxt[b] = path + (b,)
                    reach = nxt
                for j, path in reach.items():
                    if R[i][j]:
                        add(True, path)

            @lru_cache(None)
            def inward(i, j, h):
                if j-i < h or R[i][j]:
                    return None
                if h == 1:
                    return (i,j)
                for t in range(i+1, j):
                    if h % 2:
                        sub = inward(t, j, h-1)
                        if sub is not None:
                            return (i,) + sub
                    else:
                        sub = inward(i, t, h-1)
                        if sub is not None:
                            return sub + (j,)
                return None

            for i in first:
                for j in range(i+5, n+1):
                    v = inward(i, j, 5)
                    if v is not None:
                        add(False, v)
            inward.cache_clear()

            if len(clauses) == old:
                # Independent counts over ALL increasing vertex tuples.
                nr = sum(R[v[0]][v[-1]] and all(R[a][b] for a,b in zip(v,v[1:]))
                         for v in combinations(V,k))
                nb = sum(not (R[a][f] or R[b][f] or R[b][e] or R[c][e] or R[c][d])
                         for a,b,c,d,e,f in combinations(V,6))
                assert nr == nb == 0
                rows = {r: [d for d in range(1,n-(r or p)+1)
                            if var(r or p,(r or p)+d) in positive] for r in range(p)}
                print((k,6,n,p), "SAT; red gaps by i%p:", rows,
                      "MC count:", nr, "AP count:", nb, flush=True)
                return
        else:
            print((k,6,n,p), "TIMEOUT", rounds, "models;", len(clauses), "clauses", flush=True)
            return

    # Regenerate the CNF from concrete tuples, then independently check a
    # fresh Glucose refutation by unit propagation only (no search in checker).
    cnf = [clause(red, v) for red, v in clauses.values()]
    assert cnf == list(clauses)
    with Glucose3(bootstrap_with=cnf, with_proof=True) as prover:
        assert prover.solve() is False
        proof = prover.get_proof()
    checked = 0
    with Minisat22() as checker:
        conflict = any(checker.add_clause(C, no_return=False) is False for C in cnf)
        for line in list(proof) + ["0"]:
            if conflict:
                break
            if line.startswith("d"):
                continue  # retaining verified clauses is sound for RUP
            C = list(map(int, line.split()))
            assert C.pop() == 0
            ok, _ = checker.propagate(assumptions=[-x for x in C])
            assert not ok, ("non-RUP proof line", line)
            checked += 1
            conflict = not C or checker.add_clause(C, no_return=False) is False
        assert conflict
    digest = sha256("".join(" ".join(map(str,C))+" 0\n" for C in sorted(cnf)).encode()).hexdigest()
    print((k,6,n,p), "UNSAT, RUP checked;", "seed", seed, "models", rounds,
          "red/blue clauses", sum(red for red,v in clauses.values()),
          sum(not red for red,v in clauses.values()), "RUP additions", checked,
          "CNF sha256", digest, flush=True)

for k, n in [(6,28), (7,33)]:
    for p in (2,3):
        experiment(k,n,p)
```
