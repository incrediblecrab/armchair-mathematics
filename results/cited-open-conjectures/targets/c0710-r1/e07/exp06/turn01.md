```python
from itertools import combinations
from math import isqrt, prod
from fractions import Fraction as F
from shutil import which
from importlib.util import find_spec
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# First check whether the starting block is still needed after the mask filters.
L = 57
block = (0, 1, 3, 7, 8)
exc = {(8, 26, 28, 30), (14, 38, 40, 52), (19, 33, 37, 39)}
shapes = [(0, 1, 2, 3), (0, 3, 8, 14, 19, 22), (0, 2, 13, 22, 33, 35)]
forbidden = {
    tuple(b + h*x for x in shape)
    for shape in shapes
    for h in range(1, 57 // shape[-1] + 1)
    for b in range(57 - h*shape[-1])
}
pool = IDPool(start_from=58)
clauses = [[1]]  # Translate the first selected hit to zero.
clauses += CardEnc.equals(list(range(1, 58)), 13, vpool=pool,
                          encoding=EncType.seqcounter).clauses
clauses += [[-x-1 for x in shape] for shape in forbidden]

for s in range(1, 112):
    pairs = {}
    for i in range(max(0, s-56), (s+1)//2):
        j = s-i
        p = pool.id(("pair", i, j))
        pairs[j-i] = p
        clauses += [[-p, i+1], [-p, j+1], [-i-1, -j-1, p]]
    if len(pairs) <= 3:
        continue
    exceptions = []
    for D in sorted(exc):
        if all(d in pairs for d in D):
            flag = pool.id(("exception", s, D))
            exceptions.append(flag)
            clauses += [[-flag, p if d in D else -p] for d, p in pairs.items()]
    clauses += [c + exceptions for c in
                CardEnc.atmost(list(pairs.values()), 3, vpool=pool,
                               encoding=EncType.seqcounter).clauses]

witness = None
status = {True: [], False: [], None: []}
with Solver(name="g4", bootstrap_with=clauses) as solver:
    for b in range(49):
        solver.conf_budget(1800)
        ok = solver.solve_limited(assumptions=[1+b+x for x in block])
        status[ok].append(b)
        if ok and witness is None:
            M = sorted(v-1 for v in solver.get_model() if 1 <= v <= 57)
            H = set(M)
            assert len(H) == 13 and all(b+x in H for x in block)
            assert not any(set(shape) <= H for shape in forbidden)
            for s in range(1, 112):
                D = tuple(sorted(j-i for i, j in combinations(M, 2) if i+j == s))
                assert len(D) < 4 or D in exc
            witness = b, M
print("starting-block offsets SAT / UNSAT / unresolved:",
      status[True], status[False], status[None])
print("first surviving combinatorial mask (not an AP):", witness)
print("available elliptic tools:", {s: which(s) is not None for s in ("gp", "sage", "mwrank", "Magma")},
      {s: find_spec(s) is not None for s in ("cypari2", "sage", "flint")})

# Independent exact checks of both maps and the extension-count convention.
for u in (1, 11):
    X = F(u*u)
    r = tuple(isqrt(1+v*(u*u-1)) for v in block)
    assert all(z*z == 1+v*(u*u-1) for v,z in zip(block,r))
    y = prod(r[2:])
    P = (168*X-112, 168*y)
    R = (126-84/X, -84*u*y/X**2)
    for (x,z),roots in [(P,(0,32,35)), (R,(0,28,30))]:
        assert z*z == prod(x-e for e in roots)
    print("u, roots, quotient points:", u, r, tuple(map(str,P)), tuple(map(str,R)))

def square(n):
    return n >= 0 and isqrt(n)**2 == n

counts = {s: sum(square(1+120*n) for n in range(s,s+57)) for s in range(-48,1)}
print("known slope 120: best hit count and all maximizing starts:",
      max(counts.values()), [s for s,c in counts.items() if c == max(counts.values())])
print("benchmark indices:", [n for n in range(57) if square(1+24*n)])
```
