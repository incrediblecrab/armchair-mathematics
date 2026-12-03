```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

# Identify a vertex with its subset mask. The Boolean variable for mask v is v+1.
for singles in (2, 1, 0):
    sizes = [1]*singles + [2]*(5-singles)
    n = sum(sizes)
    clauses = [[-1]]
    offset = 0
    for size in sizes:
        block = ((1 << size)-1) << offset
        clauses.append([block + 1])
        if size == 2:
            clauses.extend([[-(2**j + 1)] for j in range(offset, offset+2)])
        offset += size
    for v in range(1 << n):
        for a,b,c in combinations([1+(v^(1<<i)) for i in range(n)], 3):
            clauses.extend(([v+1,-a,-b,-c],[-(v+1),a,b,c]))
    with Solver(name='cadical195', bootstrap_with=clauses, with_proof=True) as solver:
        solver.conf_budget(180000)
        t = monotonic()
        result = solver.solve_limited()
        print(sizes, len(clauses), result, round(monotonic()-t,2),
              solver.accum_stats(), flush=True)
        if result is False:
            proof = solver.get_proof()
            print("DRAT lines:",len(proof),"characters:",sum(map(len,proof)),flush=True)
        if result is True:
            print("true masks:",[i-1 for i in solver.get_model() if i>0],flush=True)
```
