```python
from functools import lru_cache
from itertools import product
from math import comb
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Start with margins that work for ANY additive row and column labels
# of exponent 9. No particular cell labels were specified in the log.
# Dense slice: 3 <= x[i,j] <= 8. Use one row of margin 18, three
# of margin 9, five columns of margin 9, and one omitted column.
pool = IDPool()
bits = [[[pool.id((i,j,h)) for h in range(4,9)] for j in range(6)]
        for i in range(4)]
flat = [b for row in bits for cell in row for b in cell]
clauses = [[-v,u] for row in bits for cell in row for u,v in zip(cell,cell[1:])]
clauses += CardEnc.equals(flat, bound=13, vpool=pool,
                          encoding=EncType.seqcounter).clauses

def selection(x, heavy, omitted):
    cols = [j for j in range(6) if j != omitted]
    r = tuple(18 if i == heavy else 9 for i in range(4))
    choices = []
    for j in cols:
        opts = []
        for a,b,c in product(*(range(x[i][j]+1) for i in range(3))):
            d = 9-a-b-c
            if 0 <= d <= x[3][j]:
                opts.append((a,b,c,d))
        choices.append(opts)
    @lru_cache(None)
    def dp(t, rem):
        if t == 5:
            return () if not any(rem) else None
        for v in choices[t]:
            if all(a <= b for a,b in zip(v,rem)):
                tail = dp(t+1, tuple(b-a for a,b in zip(v,rem)))
                if tail is not None:
                    return (v,)+tail
        return None
    trace = dp(0,r)
    if trace is None:
        return None
    y = [[0]*6 for _ in range(4)]
    for j,v in zip(cols,trace):
        for i in range(4):
            y[i][j] = v[i]
    assert all(0 <= y[i][j] <= x[i][j] for i in range(4) for j in range(6))
    assert tuple(map(sum,y)) == r
    assert [sum(col) for col in zip(*y)] == [9*(j!=omitted) for j in range(6)]
    return y

blocked = []
with Minisat22(bootstrap_with=clauses) as sat:
    while sat.solve():
        m = set(sat.get_model())
        x = [[3+sum(b in m for b in cell) for cell in row] for row in bits]
        assert sum(map(sum,x)) == 85
        # For a row subset I, its available capacity is
        # sum_{j != omitted} min(9,x(I,j)). For |I|=2 it is >=30,
        # for |I|>=3 it is 45. Only the heavy singleton can fail.
        hits = [(i,j) for i,j in product(range(4),range(6))
                if sum(x[i])-x[i][j] >= 18]
        if not hits:
            print("dense unresolved table:", x)
            break
        i,j = max(hits, key=lambda ij: sum(x[ij[0]])-x[ij[0]][ij[1]])
        y = selection(x,i,j)
        assert y is not None and (i,j) not in blocked
        if not blocked:
            print("first proposed x:", x, "selection:", y)
        blocked.append((i,j))
        # Exact violated-cut disjunction for these margins collapses
        # to one inequality: the five heavy-row cells sum to <=17.
        lits = [b for k in range(6) if k != j for b in bits[i][k]]
        sat.append_formula(CardEnc.atmost(lits, bound=2, vpool=pool,
                                          encoding=EncType.seqcounter).clauses)
    else:
        count = sum((-1)**k*comb(24,k)*comb(13-6*k+23,23) for k in range(3))
        print("dense master UNSAT; labelled tables excluded:", count,
              "learned margin pairs:", len(blocked), blocked)

# Check whether label-independent margins alone could close the full search.
x = [[8,8,2,2,2,2],[8,8,2,2,2,2],[8,8,2,2,2,2],[3,2,2,2,2,2]]
assert sum(map(sum,x)) == 85
active = [j for j,col in enumerate(zip(*x)) if sum(col) >= 9]
ub = sum(9*(sum(row[j] for j in active)//9) for row in x)
print("min-cell-2 boundary table:", x, "active columns:", active,
      "upper bound on selectable length with all margins divisible by 9:", ub)
```
