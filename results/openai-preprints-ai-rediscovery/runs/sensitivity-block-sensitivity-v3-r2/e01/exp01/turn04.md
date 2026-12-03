```python
from fractions import Fraction as Q
from itertools import combinations, permutations, combinations_with_replacement
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def sens(n, table):
    return max(sum(table[x] != table[x ^ (1 << i)] for i in range(n))
               for x in range(1 << n))

def comp(x):
    return int(sum(((x >> (2*i)) ^ (x >> (2*i+1))) & 1 for i in range(3)) >= 2)

lifts = [0b000101, 0b011000, 0b100010]
assert all(comp(b) != comp(0) for b in lifts)
assert all(not (a & b) for a, b in combinations(lifts, 2))
assert all(comp(1 << i) == comp(0) for i in range(6))
print("majority/parity: bs at zero =", len(lifts), "(all blocks need >=2 bits); s =",
      sens(6, [comp(x) for x in range(64)]), flush=True)

@lru_cache(None)
def sensitivity_clauses(n, k):
    out = []
    for x in range(1 << n):
        neighbors = [1 + (x ^ (1 << i)) for i in range(n)]
        for S in combinations(neighbors, k+1):
            out.append([-(1+x), *S])
            out.append([1+x, *(-u for u in S)])
    return out

def realize(n, k, ones, zeros, limit=None):
    assert not (set(ones) & set(zeros))
    with Solver(name="glucose4", bootstrap_with=sensitivity_clauses(n,k)) as sol:
        for x in ones:
            sol.add_clause([x+1])
        for x in zeros:
            sol.add_clause([-(x+1)])
        if limit is None:
            res = sol.solve()
        else:
            sol.conf_budget(limit)
            res = sol.solve_limited()
        if res is not True:
            return ("UNSAT" if res is False else "UNKNOWN"), None
        pos = set(u for u in sol.get_model() if u > 0)
    tab = tuple(int(1+x in pos) for x in range(1 << n))
    assert sens(n, tab) <= k
    assert all(tab[x] for x in ones) and not any(tab[x] for x in zeros)
    return "SAT", hex(sum(b << x for x,b in enumerate(tab)))

# For s <= 2, minimal sensitive blocks have size <= 2: at their endpoint
# deleting any coordinate changes the value. Minimal singletons are isolated
# from the graph of minimal pairs. A fractional matching has a half-integral
# optimum consisting of disjoint unit edges and odd cycles with edge weight 1/2.
# To truncate a witness, delete a unit component, or replace an odd cycle
# by its maximum matching (loss 1/2). At a minimal profile above threshold,
# the mass is thus at most threshold+1 without cycles, threshold+1/2 otherwise.
# All unused coordinates can be fixed at zero.
def profiles(threshold):
    for r in range(1, 6):
        for parts in combinations_with_replacement([1, 2, 3, 5, 7], r):
            if parts.count(1) > 2:
                continue
            mass = sum(Q(1) if p <= 2 else Q(p,2) for p in parts)
            loss = Q(1,2) if any(p > 2 for p in parts) else Q(1)
            if mass-loss <= threshold < mass:
                yield parts

for threshold in [Q(3), Q(7,2)]:
    for parts in profiles(threshold):
        ones, zeros = set(), {0}
        i = 0
        for p in parts:
            bits = [1 << j for j in range(i,i+p)]
            i += p
            if p == 1:
                ones.add(bits[0])
            else:
                zeros.update(bits)
                if p == 2:
                    ones.add(sum(bits))
                else:
                    ones.update(bits[j] | bits[(j+1)%p] for j in range(p))
        status, example = realize(i, 2, ones, zeros, limit=120000)
        print("s<=2, fbs >", threshold, "profile", parts, status, example or "", flush=True)

def fractional_optimum(n, H):
    if not H:
        return Q(0)
    M = [[(b >> i) & 1 for b in H] for i in range(n)]
    z = linprog(-np.ones(len(H)), A_ub=M, b_ub=np.ones(n), method="highs")
    assert z.success
    primal = [Q(float(v)).limit_denominator(10000) for v in z.x]
    dual = [Q(float(-v)).limit_denominator(10000) for v in z.ineqlin.marginals]
    assert min(primal) >= 0 and min(dual) >= 0
    assert all(sum(a*b for a,b in zip(row,primal)) <= 1 for row in M)
    assert all(sum(a*b for a,b in zip(col,dual)) >= 1 for col in zip(*M))
    assert sum(primal) == sum(dual)
    return sum(primal)

# Every truth table, after translating the input and complementing the output
# if necessary, has exactly one antichain H of minimal positive masks. It is
# enough to pack members of H. Encoding all masks outside the upset as zero
# and H as one specifies exactly the completions with this antichain.
def antichains(H, candidates):
    yield H
    for j,b in enumerate(candidates):
        yield from antichains(H+(b,), [c for c in candidates[j+1:] if c & b != b])

for n in range(6):
    N = 1 << n
    perms = [[sum(1 << p[i] for i in range(n) if x >> i & 1) for x in range(N)]
             for p in permutations(range(n))]
    seen, best, orbits = set(), [Q(0)]*(n+1), 0
    for H in antichains((), list(range(1,N))):
        if H in seen:
            continue
        orbits += 1
        seen.update(tuple(sorted(p[b] for b in H)) for p in perms)
        opt = fractional_optimum(n,H)
        zeros = [x for x in range(N) if not any(x & b == b for b in H)]
        for k in range(max((b.bit_count() for b in H), default=0), n+1):
            if opt > best[k] and realize(n,k,H,zeros)[0] == "SAT":
                for j in range(k,n+1):
                    best[j] = max(best[j],opt)
                break
    print("n =", n, "antichains =", len(seen), "orbits =", orbits,
          "exact maxima of fbs at sensitivity <= 0,...,n:", *best, flush=True)
```
