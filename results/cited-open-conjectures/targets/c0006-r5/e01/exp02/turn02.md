```python
from itertools import combinations, islice
from math import comb
import numpy as np
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

previous = {
    27: [(1,24),(1,25),(1,26),(2,7),(2,8),(3,8),(3,9),(4,6),(4,7),(4,8),(4,25),(4,26),(5,6),(5,7),(5,8),(5,9),(5,25),(5,26),(20,24),(21,25),(21,27),(22,25),(22,26),(22,27),(23,25),(23,26)],
    38: [(1,34),(1,36),(1,37),(2,8),(2,9),(2,10),(3,9),(3,10),(4,7),(4,8),(4,9),(4,36),(4,37),(5,7),(5,8),(5,9),(5,10),(5,36),(5,37),(6,8),(6,9),(6,10),(6,11),(6,36),(6,37),(27,33),(28,33),(29,34),(30,34),(30,35),(31,36),(31,38),(32,36),(32,37),(32,38),(33,36),(33,37)]
}

def experiment(n, k):
    m = k - 1
    edges = list(combinations(range(n), 2))
    if n in previous:
        free = [(i-1,j-1) for i,j in previous[n]]
    else:
        free = [(i,j) for i,j in edges if i < m or j >= n-m]
    ids = {e:i for i,e in enumerate(free, 1)}
    bits = len(free).bit_length()
    assert k*bits <= 64
    mask = (1 << bits) - 1
    baseline = np.array([False] + [j-i >= m for i,j in free])
    p = tuple(i//2 if i%2 == 0 else k-1-i//2 for i in range(k))
    patterns = [list(zip(range(k), (*range(1,k),0))), list(zip(p,p[1:]))]

    # Each k-subset contributes precisely the two clauses from the definitions.
    # A fixed edge of the wrong colour discards a copy; matching fixed edges
    # are removed from its clause. No path-completion criterion is used.
    tables = []
    for c in range(2):
        T = np.zeros((n,n), dtype=np.uint16)
        for i,j in edges:
            T[i,j] = T[j,i] = ids.get((i,j), 0 if (j-i >= m) == (c == 0) else 65535)
        tables.append(T)
    packed = [[],[]]
    checked = 0
    it = combinations(range(n), k)
    while batch := list(islice(it, 32768)):
        v = np.asarray(batch, dtype=np.intp)
        checked += len(v)
        for c,pat in enumerate(patterns):
            a = np.column_stack([tables[c][v[:,i],v[:,j]] for i,j in pat])
            a = np.sort(a[a.max(axis=1) != 65535], axis=1)
            code = np.zeros(len(a), dtype=np.uint64)
            for col in a.T:
                code = (code << bits) | col
            packed[c].append(np.unique(code))
    assert checked == comb(n,k)
    bank = []
    for c in range(2):
        x = np.unique(np.concatenate(packed[c]))
        packed[c].clear()
        bank.append(np.column_stack([((x >> (bits*i)) & mask).astype(np.uint16)
                                     for i in range(k-c)]))
    print("DIRECT", n, "subsets", checked, "distinct projected MC,AP clauses",
          [len(a) for a in bank], flush=True)

    def clause(c, row):
        return [(-1 if c == 0 else 1)*int(x) for x in row if x]

    if n in previous:
        f = WCNF()
        for c,M in enumerate(bank):
            for row in M:
                f.append(clause(c,row))
        for i in range(1,len(free)+1):
            f.append([i if baseline[i] else -i], weight=1)
        with RC2(f) as opt:
            model = opt.compute()
            assert model is not None
            pos = {x for x in model if x > 0}
            flips = {e for e,i in ids.items() if (i in pos) != baseline[i]}
            assert len(flips) == opt.cost

        # Fresh literal vertex-subset counts of the minimized witness.
        R = np.zeros((n,n), dtype=bool)
        for i,j in edges:
            R[i,j] = R[j,i] = (j-i >= m) ^ ((i,j) in flips)
        counts = [0,0]
        it = combinations(range(n),k)
        while batch := list(islice(it,32768)):
            v = np.asarray(batch)
            for c,pat in enumerate(patterns):
                good = np.ones(len(v),dtype=bool)
                for i,j in pat:
                    good &= R[v[:,i],v[:,j]] == (c == 0)
                counts[c] += int(good.sum())
        assert counts == [0,0]
        print("LOWER", n, "counts", counts, "minimum flips WITHIN supplied list",
              sorted((i+1,j+1) for i,j in flips), flush=True)
        return

    # Find a small inconsistent subset of the direct clauses, then prove it
    # again from scratch and check every DRUP addition by unit propagation.
    used = []
    rng = np.random.default_rng(413)
    with Solver(name="m22") as s:
        for c,M in enumerate(bank):
            for row in M[M[:,3] == 0]:
                cl = clause(c,row)
                s.add_clause(cl)
                used.append(cl)
        s.set_phases([i if baseline[i] else -i for i in range(1,len(free)+1)])
        rounds = 0
        while s.solve():
            red = baseline.copy()
            for lit in s.get_model():
                red[abs(lit)] = lit > 0
            added = 0
            for c,M in enumerate(bank):
                match = red.copy() if c == 0 else ~red
                match[0] = True
                bad = np.flatnonzero(match[M].all(axis=1))
                if len(bad) > 400:
                    bad = np.concatenate((bad[:100], rng.choice(bad[100:],300,replace=False)))
                for j in bad:
                    cl = clause(c,M[j])
                    s.add_clause(cl)
                    used.append(cl)
                added += len(bad)
            assert added, "direct formula unexpectedly has an avoiding colouring"
            rounds += 1
    with Solver(name="g4", bootstrap_with=used, with_proof=True) as prover:
        assert not prover.solve()
        proof = prover.get_proof()
    steps = 0
    with Solver(name="m22", bootstrap_with=used) as checker:
        for line in list(proof) + ["0"]:
            if line.startswith("d"):
                continue
            cl = list(map(int,line.split()))
            assert cl.pop() == 0
            consistent, _ = checker.propagate(assumptions=[-x for x in cl])
            assert not consistent, ("non-RUP step", steps, cl)
            steps += 1
            if not cl:
                break
            checker.add_clause(cl)
    print("RESTRICTED UNSAT independently RUP-checked", n,
          "rounds", rounds, "input clauses used", len(used), "RUP steps", steps, flush=True)

for n,k in [(28,6),(27,6),(39,7),(38,7)]:
    experiment(n,k)
```
