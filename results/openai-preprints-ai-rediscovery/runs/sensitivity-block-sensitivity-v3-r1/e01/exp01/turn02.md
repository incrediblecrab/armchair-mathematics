```python
from itertools import combinations
from math import isqrt
from time import monotonic
from pysat.solvers import Minisat22

def search(b, sizes, budget):
    # Restrict to the union of disjoint inclusion-minimal witnesses.
    # Their indicators are 1, and all proper submasks are 0.
    n, k = sum(sizes), isqrt(b - 1)
    N = 1 << n
    start = monotonic()
    with Minisat22() as sat:
        sat.add_clause([-1])
        pos = 0
        for size in sizes:
            mask = ((1 << size) - 1) << pos
            pos += size
            sat.add_clause([mask + 1])
            sub = mask
            while sub:
                sub = (sub - 1) & mask
                sat.add_clause([-(sub + 1)])

        # A row (p,m) at color y counts sensitive coordinates with
        # input bit equal to y and different from y, respectively.
        # Its cost is p+m*t at 0, p+m/t at 1.
        # If any m>0 occurs, that negative edge gives m>=1 at BOTH
        # endpoints, so 1/sqrt(b)<t<sqrt(b). Otherwise t=1 suffices.
        def possible(p, m):
            return p <= k and b-m > 0 and (b-m)**2 > b*p*p

        flags = [{}, {}]
        last = N
        for y in (0, 1):
            for p in range(k + 1):
                for m in range(1, n-p+1):
                    if possible(p, m):
                        last += 1
                        flags[y][p, m] = last

        for (p, m), v in flags[0].items():
            for (r, h), w in flags[1].items():
                # m*h < (sqrt(b)-p)*(sqrt(b)-r)
                d = b + p*r - m*h
                if d <= 0 or d*d <= b*(p+r)**2:
                    sat.add_clause([-v, -w])

        for x in range(N):
            for y in (0, 1):
                # If x has color y, each literal here is false exactly
                # when the corresponding neighbor is sensitive.
                sign = 1 if y else -1
                guard = -sign * (x+1)
                P, M = [], []
                for i in range(n):
                    group = P if (x >> i) & 1 == y else M
                    group.append(sign * ((x ^ (1 << i)) + 1))
                for u in combinations(P, k+1):
                    sat.add_clause([guard, *u])
                for p in range(min(k, len(P)) + 1):
                    for m in range(1, len(M)+1):
                        v = flags[y].get((p,m))
                        tail = [v] if v else []
                        for u in combinations(P, p):
                            for w in combinations(M, m):
                                sat.add_clause([guard, *u, *w, *tail])
                        if not v:
                            break

        sat.conf_budget(budget)
        ans = sat.solve_limited()
        print("threshold squared", b, "blocks", sizes,
              {False:"UNSAT", True:"SAT", None:"budget exhausted"}[ans],
              "conflicts", sat.accum_stats()["conflicts"],
              "seconds", round(monotonic()-start, 2), flush=True)
        if ans:
            model = sat.get_model()
            print("seed truth table:",
                  hex(sum((model[x] > 0) << x for x in range(N))))

# For b=5, each minimal block has size <=2 and at most two are
# singletons, since those quantities separately lower-bound L.
# Thus these cover b=5 at arbitrary arity, not just arities 8..10.
for a in (2, 1, 0):
    search(5, [1]*a + [2]*(5-a), 40000)
```
