```python
from itertools import combinations
from pysat.solvers import Solver

# A restriction witness: retain whole odd cycles of minimal sensitive pairs,
# freeze all other inputs at zero. Only enforce budgets inside a Hamming ball.
# UNSAT here therefore also excludes unrestricted completions containing the pattern.
def test(cycles, radius, Lnum=3, Lden=1, rnum=1, rden=1):
    n = sum(cycles)
    V = [x for x in range(1 << n) if x.bit_count() <= radius]
    vid = {x:i+1 for i,x in enumerate(V)}
    clauses = [[-vid[0]]] + [[-vid[1 << i]] for i in range(n)]
    offset = 0
    for length in cycles:
        for i in range(length):
            m = (1 << (offset+i)) | (1 << (offset+(i+1)%length))
            clauses.append([vid[m]])
        offset += length
    for x in V:
        adds = [vid[x ^ (1<<i)] for i in range(n)
                if not x & (1<<i) and x ^ (1<<i) in vid]
        dels = [vid[x ^ (1<<i)] for i in range(n) if x & (1<<i)]
        for y in (0,1):
            # Sensitive additions cost 1, deletions cost r. Budget L*w(y).
            budget = Lnum * (rnum if y else rden)
            ca, cd = Lden*rden, Lden*rnum
            for d in range(len(dels)+1):
                a = max(0, (budget-cd*d)//ca+1)
                if a > len(adds) or (d and ca*a+cd*(d-1)>budget):
                    continue
                sign = 1 if y else -1
                for D in combinations(dels,d):
                    for A in combinations(adds,a):
                        clauses.append([-sign*vid[x], *(sign*v for v in D+A)])
    with Solver(name='g4', bootstrap_with=clauses) as s:
        s.conf_budget(18000)
        ans = s.solve_limited()
        if ans and radius >= n:
            model = {v for v in s.get_model() if v>0}
            ones = {x for x in V if vid[x] in model}
            for x in V:
                cost = sum(rnum if x >> i & 1 else rden for i in range(n)
                           if ((x^(1<<i)) in ones) != (x in ones))
                assert cost*Lden <= Lnum*(rnum if x in ones else rden)
        return {True:'SAT',False:'UNSAT',None:'limit'}[ans]

for cycles in [(3,3),(5,),(7,),(3,5),(9,),(3,3,3)]:
    for radius in sorted({3,4,sum(cycles)}):
        status = test(cycles,radius)
        print(cycles, radius, status, flush=True)
        if status == 'UNSAT':
            break
```
