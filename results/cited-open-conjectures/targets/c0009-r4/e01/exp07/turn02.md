```python
from functools import lru_cache
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

def probe(b, d, pairs_only, budget):
    start = monotonic()
    t, a, q = (2*b-1)*d-1, 2*b*d, (b-3)*d
    ranks = tuple(range(t-q))
    nv = 0

    def var():
        nonlocal nv
        nv += 1
        return nv

    def neg(p):
        return not p if type(p) is bool else -p

    with Glucose4() as sat:
        def clause(*lits):
            if not any(p is True for p in lits):
                sat.add_clause([p for p in lits if p is not False])

        l, v, c = ([[var() for _ in range(t)] for _ in range(t)]
                   for _ in range(3))
        active = [var() for _ in ranks]
        for x in range(t):
            for k in range(t-1):
                clause(-l[x][k+1], l[x][k])
                clause(-v[x][k], v[x][k+1])
            for z in range(t):
                for k in ranks:
                    # Only use closing reds forced by a blue path with
                    # second-block rank k and penultimate-block rank k+q.
                    clause(-active[k], l[x][k], v[z][k+q], c[x][z])

        def encode(blocks):
            n = t*len(blocks)
            def red(i, j):
                I, x = divmod(i, t)
                J, z = divmod(j, t)
                p, r = blocks[I], blocks[J]
                if p == r: return True
                if (p, r) == (0, 1): return l[x][z]
                if (p, r) == (b-2, b-1): return v[z][x]
                if (p, r) == (0, b-1): return c[x][z]
                return False

            @lru_cache(None)
            def state(s, i, j, m):
                if m >= a or m > j-i+1: return False
                if m <= (t-i%t if s == 0 else j%t+1): return True
                return var()

            for w in range(1, n):
                for i in range(n-w):
                    j = i+w
                    edge = red(i, j)
                    for m in range(2, min(a,w+1)+1):
                        for s in (0, 1):
                            dest = state(s,i,j,m)
                            if dest is True: continue
                            clause(neg(state(s,i+s,j-1+s,m)), dest)
                            clause(neg(edge), neg(state(1-s,i+1-s,j-s,m-1)), dest)
            state.cache_clear()

        if pairs_only:
            for blocks in [(0,1), (b-2,b-1), (0,b-1)]:
                encode(blocks)
        else:
            encode((0,1,b-2,b-1))

        def solve(K):
            left = budget-(monotonic()-start)
            if left < 0.1: return None
            args = [p if k in K else -p for k,p in enumerate(active)]
            timer = Timer(left, sat.interrupt)
            timer.daemon = True
            timer.start()
            try:
                ans = sat.solve_limited(assumptions=args, expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sat.clear_interrupt()
            return ans

        tag = (b,d,"pairs" if pairs_only else "four blocks")
        res = solve(ranks)
        print(tag, "all ranks:", {True:"SAT", False:"UNSAT", None:"timeout"}[res],
              flush=True)
        if res is not False:
            return

        # A SAT instance for missing ranks is only a relaxed diagnostic,
        # not a counterexample. Retain only genuinely UNSAT subsets.
        K = set(ranks)
        for k in (*ranks[::2], *ranks[1::2]):
            trial = K-{k}
            result = solve(trial)
            if result is None: break
            if result is False: K = trial
        print(tag, "sufficient ranks:", sorted(K), flush=True)

        if b == 5 and d == 1:
            minimal = []
            for size in range(len(ranks)+1):
                for tup in combinations(ranks,size):
                    S = set(tup)
                    if any(T <= S for T in minimal): continue
                    result = solve(S)
                    if result is None:
                        print(tag,"enumeration incomplete", flush=True)
                        return
                    if result is False: minimal.append(S)
            print(tag, "all inclusion-minimal sufficient sets:",
                  [sorted(S) for S in minimal], flush=True)

for b,d,budget in [(5,1,24), (6,1,18), (5,2,35), (8,1,28), (6,2,28)]:
    for pairs in (True,False):
        probe(b,d,pairs,budget)
```
