```python
from functools import cache
from itertools import combinations
from math import comb
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

def experiment(sizes):
    n = sum(sizes)
    block = [t for t, size in enumerate(sizes) for _ in range(size)]
    A, B, C, D = groups = [[i for i in range(n) if block[i] == t] for t in range(4)]
    red = {}
    nv = 0

    def fresh():
        nonlocal nv
        nv += 1
        return nv

    for i, j in combinations(range(n), 2):
        gap = block[j] - block[i]
        red[i, j] = False if gap == 0 else True if gap == 2 else fresh()

    base = []
    for a in A:
        for c in C:
            s = fresh()
            base.extend([-red[a, b], -red[b, c], s] for b in B)
            base.extend([-red[a, d], -red[c, d], -s] for d in D)

    def negate(x):
        return not x if type(x) is bool else -x

    # Generate direct avoidance clauses for zigzags with a short interface
    # prefix. After the first within-block edge, the whole suffix is in that block.
    def short_clauses(cap):
        out = set()
        def visit(v, lo, hi, right, edges):
            need = 9 - len(edges)
            g = groups[block[v]]
            if need == 0 or min(hi, g[-1]) - max(lo, g[0]) + 1 >= need:
                out.add(tuple(sorted(edges)))
                return
            if len(edges) == cap:
                return
            choices = range(lo + need - 1, hi + 1) if right else range(lo, hi - need + 2)
            for w in choices:
                e = red[min(v, w), max(v, w)]
                if type(e) is int:
                    visit(w, lo if right else w + 1, w - 1 if right else hi,
                          not right, edges + (e,))
        for i in range(n - 9):
            visit(i, i + 1, n - 1, True, ())
        return sorted(out, key=lambda c: (len(c), c))

    # Full encoding. A state is forced true whenever the specified anchored
    # path exists. Only the length-10 left-anchored states are forbidden.
    dp = []
    @cache
    def state(i, j, m, left):
        if j - i + 1 < m:
            return False
        if m == 1 or block[i] == block[j]:
            return True
        skip = state(i, j-1, m, True) if left else state(i+1, j, m, False)
        blue = negate(red[i, j])
        if skip is True or blue is False:
            return skip
        tail = state(i+1, j, m-1, False) if left else state(i, j-1, m-1, True)
        if tail is False:
            return skip
        take = [x for x in (blue, tail) if x is not True]
        if not take:
            return True
        if skip is False and len(take) == 1:
            return take[0]
        u = fresh()
        if skip is not False:
            dp.append([-skip, u])
        dp.append([-x for x in take] + [u])
        return u

    def colouring(model):
        positive = {x for x in model if x > 0}
        def r(i, j):
            x = red[min(i, j), max(i, j)]
            return x if type(x) is bool else x in positive
        return r

    def blue_count(r):
        @cache
        def count(i, j, m, left):
            if j - i + 1 < m:
                return 0
            if m == 1:
                return 1
            if left:
                return count(i, j-1, m, True) + (not r(i,j)) * count(i+1, j, m-1, False)
            return count(i+1, j, m, False) + (not r(i,j)) * count(i, j-1, m-1, True)
        return sum(count(i, n-1, 10, True) for i in range(n-9))

    def certify_model(r):
        rb = {(a,c) for a in A for c in C if any(r(a,b) and r(b,c) for b in B)}
        rd = {(a,c) for a in A for c in C if any(r(a,d) and r(c,d) for d in D)}
        cycles = sum(r(a,b) and r(b,c) and r(c,d) and r(a,d)
                     for a,b,c,d in combinations(range(n),4))
        # Independent increasing-tuple check. Fix ranks 1..5, then insert
        # ranks 6..10 in increasing order, checking their required blue edges.
        adj = [sum(1 << j for j in range(n) if i != j and not r(i,j)) for i in range(n)]
        paths = 0
        for x in combinations(range(n-5), 5):
            allowed = [adj[x[4]]] + [adj[x[t]] & adj[x[t-1]] for t in (4,3,2,1)]
            def extend(p, last):
                mask = allowed[p] & ~((1 << (last+1))-1) & ((1 << (n-4+p))-1)
                if p == 4:
                    return mask.bit_count()
                total = 0
                while mask:
                    bit = mask & -mask
                    mask -= bit
                    total += extend(p+1, bit.bit_length()-1)
                return total
            paths += extend(0, x[-1])
        print("route support sizes B,D,intersection:", len(rb), len(rd), len(rb & rd))
        print("red MC4:", cycles, "/", comb(n,4), "blue AP10:", paths, "/", comb(n,10))
        assert not (rb & rd) and cycles == paths == 0
        for name, g, h in (("AB",A,B), ("BC",B,C), ("CD",C,D), ("AD",A,D)):
            print(name, "/".join("".join(str(int(r(i,j))) for j in h) for i in g))
        print("1=red; rows and columns increasing", flush=True)

    def check_refutation(cnf, proof):
        # Ignore deletions. Accept a learned clause only if unit propagation
        # contradicts its negation in the already-verified database.
        additions = 0
        with Minisat22(bootstrap_with=cnf) as verifier:
            for line in (proof or []) + ["0"]:
                if line.startswith("d"):
                    continue
                clause = [int(x) for x in line.split()]
                assert clause.pop() == 0
                ok, _ = verifier.propagate(assumptions=[-x for x in clause])
                if ok:
                    return False, additions, clause[:12]
                additions += 1
                if not clause or not verifier.add_clause(clause, no_return=False):
                    return True, additions, None

    print("\nprofile", sizes, "interface bits", sum(type(e) is int for e in red.values()),
          "selectors", len(A)*len(C), "route clauses", len(base), flush=True)
    for cap, full, budget in [(3, False, 4000), (4, False, 10000), (4, True, 90000)]:
        short = short_clauses(cap)
        if full:
            for i in range(n-9):
                root = state(i, n-1, 10, True)
                if root is not False:
                    dp.append([] if root is True else [-root])
        cnf = base + short + (dp if full else [])
        start = monotonic()
        with Glucose4(bootstrap_with=cnf, with_proof=True) as solver:
            solver.conf_budget(budget)
            ans = solver.solve_limited()
            print("cap", cap, "full", full, "direct clauses", len(short), "DP clauses", len(dp),
                  "solver", ans, "conflicts", solver.accum_stats()["conflicts"],
                  "seconds", round(monotonic()-start,2), flush=True)
            if ans is False:
                checked = check_refutation(cnf, solver.get_proof())
                print("RUP verified, additions through contradiction, first failure:", checked, flush=True)
                if checked[0]:
                    return
            elif ans is True:
                r = colouring(solver.get_model())
                paths = blue_count(r)
                print("exact blue AP10 count in this model:", paths, flush=True)
                if paths == 0:
                    certify_model(r)
                    return
                assert not full
    print("profile unresolved", flush=True)

for profile in [(8,8,8,8), (9,8,8,7)]:
    experiment(profile)
```
