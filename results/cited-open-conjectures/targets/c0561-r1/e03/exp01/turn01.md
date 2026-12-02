```python
from itertools import permutations
from collections import Counter
from importlib.util import find_spec
from shutil import which

# Estimate an exhaustive split of the member bits, independent of SAT heuristics.
# With {6,7} pinned, sections 00,01,10 are five-coordinate antichains;
# section 11 is exactly {empty}. Fix section 00 up to permutations of [5].
Q = range(32)
up = [sum(1 << y for y in Q if x & y == x) for x in Q]
comp = [up[x] | sum(1 << y for y in Q if x & y == y) for x in Q]
def antichains(pool, a=0):
    yield a
    while pool:
        b = pool & -pool
        pool ^= b
        yield from antichains(pool & ~comp[b.bit_length()-1], a | b)
ac = list(antichains((1 << 32)-1))
def members(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b
perms = [[sum(1 << p[i] for i in range(5) if x >> i & 1) for x in Q]
         for p in permutations(range(5))]
seen, reps = set(), []
for a in ac:
    if a in seen:
        continue
    aa = list(members(a))
    orb = {sum(1 << p[x] for x in aa) for p in perms}
    seen.update(orb)
    reps.append((a, len(orb)))
assert len(seen) == len(ac) == 7581
cases = labeled = 0
for a, orb in reps:
    if a & 1:
        continue
    forbid = 1
    for x in members(a):
        forbid |= up[x]
    k = sum(not (b & forbid) for b in ac)
    cases += k*(k+1)//2
    labeled += orb*k*k
print("five-cube antichains, orbits, pair-pin unordered section cases, labeled families:",
      len(ac), len(reps), cases, labeled, flush=True)
print("tools:", {t:which(t) for t in ('c++','drat-trim','veripb','roundingsat')},
      "pypblib:", bool(find_spec("pypblib")), flush=True)

# Try the literal PB formulation first, with a conflict budget (UNKNOWN is not UNSAT).
if find_spec("pypblib"):
    from pysat.pb import PBEnc
    from pysat.solvers import Glucose4
    for pin in (1, 3):
        X = [b for b in range(128) if b == pin or (b & pin) not in (b, pin)]
        x = {b:i+1 for i,b in enumerate(X)}
        top = len(X)
        clauses = [[x[pin]]]
        for b in X:
            for c in X:
                if b != c and b & c == b:
                    clauses.append([-x[b], -x[c]])
        zw = []
        for s in range(128):
            if s.bit_count() > 3:
                continue
            top += 1
            z = top
            zw.append((z, (105,90,70,42)[s.bit_count()]))
            cover = [z]
            for t in range(s+1):
                if t & s != t:
                    continue
                top += 1
                cover.append(top)
                clauses.extend([[-top, -x[b]] for b in X if b & s == t])
            clauses.append(cover)
        terms = zw + [(-x[b],105) for b in X]
        pb = PBEnc.atmost(lits=[l for l,w in terms], weights=[w for l,w in terms],
                          bound=105*len(X)-14, top_id=top)
        clauses.extend(pb.clauses)
        with Glucose4(bootstrap_with=clauses, with_proof=True) as sol:
            sol.conf_budget(3000)
            ans = sol.solve_limited()
            print("pin", pin, "clauses", len(clauses), "feasibility", ans, flush=True)
            if ans is True:
                pos = set(sol.get_model())
                fam = [b for b in X if x[b] in pos]
                h = Counter(s.bit_count() for s in range(128)
                            if len({s & b for b in fam}) == 1 << s.bit_count())
                D = sum(w*h[j] for j,w in enumerate((105,90,70,42)))-105*len(fam)
                assert D <= -14
                print("fiber masks", fam, "h", sorted(h.items()), "D", D)
            elif ans is False:
                proof = sol.get_proof()
                print("proof lines", len(proof), "last", proof[-1:])
```
