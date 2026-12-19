```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# For each parity basis M and short-row parity h, decide EXACTLY whether
# some lift M+2H mod 4 defeats every quarter-scale ordinary-long-term choice.
# SAT is over H only, not over the choices of terms.
def parity_map(cols):
    out = [0]
    for c in cols:
        out += [v ^ c for v in out]
    return out

def run(r):
    n = 1 << r
    wt = [x.bit_count() for x in range(n)]
    rowperms = [parity_map([1 << i for i in p]) for p in permutations(range(r))]
    kernels = [[b for b in range(n) if wt[b & h] % 2 == 0] for h in range(n)]
    def var(b,i):
        return 1 + (b-1)*r + i
    def gate(b):
        return 1 + (n-1)*r + b
    xor_clauses = []
    for b in range(1,n):
        p = b & -b
        if p == b:
            continue
        for i in range(r):
            a,c,z = var(p,i),var(b^p,i),var(b,i)
            xor_clauses.extend([[-a,-c,-z],[a,c,-z],[a,-c,z],[-a,c,z]])
    seen = set()
    counts = Counter()
    examples = {}
    for cols in combinations(range(1,n),r):
        if cols in seen:
            continue
        m = parity_map(cols)
        if len(set(m)) != n:
            continue
        orbit = {tuple(sorted(p[c] for c in cols)) for p in rowperms}
        seen.update(orbit)
        mass = len(orbit)
        counts["classes"] += 1
        if m[-1] == n-1: # b=0, t=all ones always succeeds
            continue
        # A bad lift must have H*b in allowed[b] for every b in ker h.
        weights = [{wt[t]+wt[m[t]^c] for t in range(n)} for c in range(n)]
        allowed = {}
        for b in range(1,n):
            v = 4*r-wt[b]-wt[m[b]]
            if v%2:
                continue
            base = 0
            for i in range(r):
                s = sum((col>>i)&1 for j,col in enumerate(cols) if b>>j&1)
                base |= (((-s)%4)>>1)<<i
            allowed[b] = {H for H in range(n) if v//2 not in weights[H^base]}
        hard = [h for h in range(n) if all(allowed.get(b,{0}) for b in kernels[h])]
        if not hard:
            continue
        clauses = list(xor_clauses)
        for b,A in allowed.items():
            for H in set(range(n))-A:
                clauses.append([-gate(b)]+[(-1 if H>>i&1 else 1)*var(b,i) for i in range(r)])
        with Solver(name='g4',bootstrap_with=clauses) as solver:
            for h in hard:
                active = [gate(b) for b in kernels[h] if b in allowed]
                if not solver.solve(assumptions=active):
                    continue
                counts["unresolved (basis,h)"] += mass
                if h==0:
                    counts["unresolved basis, unrestricted"] += mass
                kind = 'h=0' if h==0 else 'h nonzero'
                if kind not in examples:
                    model = set(solver.get_model())
                    A = np.array([[((col>>i)&1) + 2*(var(1<<j,i) in model)
                                   for j,col in enumerate(cols)] for i in range(r)])
                    y = np.array(list(product(range(4),repeat=r)))
                    x = (-y@A.T)%4
                    parity = np.array([(h>>j)&1 for j in range(r)])
                    hits = np.count_nonzero(((x+y).sum(axis=1)==4*r)&((y@parity)%2==0))
                    assert hits == 0
                    examples[kind] = (A.tolist(),parity.tolist(),int(hits))
    print("r =",r,"parity bases unordered =",len(seen),"classes =",counts['classes'])
    print("all lifts covered, ignoring short row (valid q >= 4*d_short):",
          len(seen)-counts["unresolved basis, unrestricted"],"/",len(seen))
    print("all lifts covered, with specified short-row parity (valid q = 2*d_short):",
          n*len(seen)-counts["unresolved (basis,h)"],"/",n*len(seen))
    print("quarter-scale failures only, not counterexamples:",examples,flush=True)
for r in (3,5):
    run(r)
```
