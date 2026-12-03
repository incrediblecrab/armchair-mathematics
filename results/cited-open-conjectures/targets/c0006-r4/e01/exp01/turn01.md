```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def run(k, ell, n, seconds):
    start = monotonic()
    q = ell - 1
    a, b = 2*q, n - 2*q
    U = (*range(a), *range(b, n))
    free = list(combinations(U, 2))
    edges = list(combinations(range(n), 2))
    bit = {e: 1 << h for h, e in enumerate(free)}
    full = (1 << len(free)) - 1
    gap = sum(bit[e] for e in free if e[1] - e[0] < q)

    def isblue(i, j, model):
        v = bit.get((i, j), 0)
        return bool(model & v) if v else j-i < q

    def counts(model):
        blue = {(i,j) for i,j in edges if isblue(i,j,model)}
        pred = [[i for i in range(j) if (i,j) not in blue] for j in range(n)]
        red_count = 0
        for i in range(n):
            ways = [int(j == i) for j in range(n)]
            for _ in range(k-1):
                ways = [sum(ways[h] for h in p) for p in pred]
            red_count += sum(ways[j] for j in range(i+1,n) if (i,j) not in blue)
        left = right = {e: 1 for e in blue}
        for _ in range(q-1):
            left, right = (
                {(i,j): sum(right.get((h,j),0) for h in range(i+1,j)) for i,j in blue},
                {(i,j): sum(left.get((i,h),0) for h in range(i+1,j)) for i,j in blue}
            )
        return red_count, sum(left.values())

    # Each mask records the free edges of a possible monochromatic witness.
    # For MC, fix the selected subset of U. The remaining t vertices form
    # one middle run. All feasible placements give the same projected clause.
    red, blue = set(), set()
    for t in range(k+1):
        for s in combinations(U, k-t):
            if t:
                L = tuple(x for x in s if x < a)
                R = s[len(L):]
                lo = max(a, L[-1]+q) if L else a
                hi = min(b-1, R[0]-q) if R else b-1
                if lo+(t-1)*q > hi:
                    continue
                v = L + tuple(range(lo,lo+t*q,q)) + R
            else:
                v = s
            m = 0
            for i,j in (*zip(v,v[1:]), (v[0],v[-1])):
                z = bit.get((i,j),0)
                assert z or j-i >= q
                m |= z
            red.add(m)

    def stair(i,j,d,move_left,mask):
        z = bit.get((i,j),0)
        if not z and j-i >= q:
            return
        mask |= z
        if d == q:
            blue.add(mask)
        elif move_left:
            for h in range(i+1,j):
                stair(h,j,d+1,False,mask)
        else:
            for h in range(i+1,j):
                stair(i,h,d+1,True,mask)
    for i,j in edges:
        stair(i,j,1,True,0)

    def minimal(pool):
        kept = set()
        for m in sorted(pool,key=int.bit_count):
            s = (m-1) & m
            while s and s not in kept:
                s = (s-1) & m
            if s not in kept:
                kept.add(m)
        return sorted(kept)

    red, blue = minimal(red), minimal(blue)
    print("instance", (k,ell,n), "free",len(free), "gap counts",counts(gap),
          "minimal clause counts by width (MC, AP)",
          [dict(sorted(Counter(m.bit_count() for m in p).items())) for p in (red,blue)],
          flush=True)

    def lits(m,sign):
        while m:
            z = m & -m
            yield sign*z.bit_length()
            m ^= z

    with Solver(name="g4") as sat:
        sat.add_clause([len(free),-len(free)])
        sat.set_phases([h if gap & (1 << (h-1)) else -h for h in range(1,len(free)+1)])
        added = set()
        model = gap
        rounds = 0
        while True:
            bad_r = [m for m in red if not (m & model)]
            bad_b = [m for m in blue if not (m & (full ^ model))]
            if not bad_r and not bad_b:
                cert = counts(model)
                assert cert == (0,0)
                print("SAT", (k,ell,n), "exact (MC, AP) counts", cert,
                      "all blue edges (1-based); all others red:",
                      [(i+1,j+1) for i,j in edges if isblue(i,j,model)],flush=True)
                return
            for sign,pool in ((1,red if rounds == 16 else bad_r),
                              (-1,blue if rounds == 16 else bad_b)):
                for m in pool:
                    if (sign,m) not in added:
                        sat.add_clause(list(lits(m,sign)))
                        added.add((sign,m))
            rounds += 1
            while True:
                sat.conf_budget(4000)
                status = sat.solve_limited()
                if status is not None:
                    break
                if monotonic()-start >= seconds:
                    print("UNRESOLVED", (k,ell,n), "rounds",rounds,"clauses",len(added),
                          "stats",sat.accum_stats(),flush=True)
                    return
            if not status:
                print("restricted UNSAT", (k,ell,n), "rounds",rounds,
                      "witness clauses used",len(added),"stats",sat.accum_stats(),flush=True)
                return
            model = sum(1 << (v-1) for v in sat.get_model() if 0 < v <= len(free))

run(10,4,29,65)
run(8,6,38,195)
```
