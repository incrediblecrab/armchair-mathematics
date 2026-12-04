```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pysat.solvers import Minisat22

# Every requested seed has strict weighted ratio < 3. Restrict to at
# most four of its minimal rows, freezing all other coordinates at zero.
# On these cubes all positive ratio breakpoints for the relaxed cap 3
# are rational; a feasible table at a breakpoint also works nearby.
cuts = set()
for a in range(9):
    for b in range(9-a):
        if b and a < 3:
            cuts.add(F(3-a, b))
        if a and b < 3:
            cuts.add(F(a, 3-b))
cuts = [F(0)] + sorted(cuts)
intervals = list(zip(cuts, cuts[1:] + [None]))
samples = [(l+h)/2 if h is not None else l+1 for l,h in intervals]

def forbidden(n, r, out):
    u, v = r.numerator, r.denominator
    cap = 3 * (u if out else v)
    return tuple((a,b) for a in range(n+1) for b in range(n+1-a)
                 if a*v+b*u >= cap
                 and (not a or (a-1)*v+b*u < cap)
                 and (not b or a*v+(b-1)*u < cap))

@lru_cache(None)
def check(p, q, forb0, forb1):
    n = p+2*q
    with Minisat22() as s:
        # Positive variable 1+x means g(x)=true.
        s.add_clause([-1])
        for i in range(p):
            s.add_clause([1+(1 << i)])
        for j in range(q):
            i = p+2*j
            s.add_clause([1+(3 << i)])
            for k in (i,i+1):
                s.add_clause([-(1+(1 << k))])
        for x in range(1 << n):
            up = [1+(x^(1<<i)) for i in range(n) if not x&(1<<i)]
            dn = [1+(x^(1<<i)) for i in range(n) if x&(1<<i)]
            for out, mins in enumerate((forb0,forb1)):
                guard, sign = (-(1+x),1) if out else (1+x,-1)
                for a,b in mins:
                    if a > len(up) or b > len(dn):
                        continue
                    for A in combinations(up,a):
                        prefix = [guard] + [sign*t for t in A]
                        for B in combinations(dn,b):
                            s.add_clause(prefix + [sign*t for t in B])
        s.conf_budget(18000)
        ans = s.solve_limited()
        if ans:
            model = {t for t in s.get_model() if t > 0}
            for x in range(1<<n):
                out = (1+x in model)
                dirs = [i for i in range(n)
                        if ((1+(x^(1<<i)) in model) != out)]
                b = sum((x>>i)&1 for i in dirs)
                a = len(dirs)-b
                assert not any(c <= a and d <= b
                               for c,d in (forb1 if out else forb0))
        return 'SAT' if ans else 'UNSAT' if ans is False else 'UNKNOWN'

results = {}
for k in range(1,5):
    for p in range(min(2,k)+1):
        q = k-p
        row = []
        for j,r in enumerate(samples):
            if any(results[parent][j] == 'UNSAT' for parent in
                   ((p-1,q),(p,q-1)) if parent in results):
                row.append('UNSAT')
            else:
                n = p+2*q
                row.append(check(p,q,forbidden(n,r,False),forbidden(n,r,True)))
        results[p,q] = row
        if k >= 3:
            start = 0
            pieces = []
            for end in range(1,len(row)+1):
                if end == len(row) or row[end] != row[start]:
                    pieces.append((str(intervals[start][0]),
                                   str(intervals[end-1][1] or "inf"),row[start]))
                    start = end
            print("singletons,pairs =", (p,q), "open intervals:", pieces, flush=True)
```
