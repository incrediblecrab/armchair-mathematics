```python
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from time import monotonic

# Look for a quota-jump obstruction across entire languages of excursion words.
# Each column is (sign, magnitude in row 1, magnitude in row 2).
# The first alphabet in particular can change which row finds an item expensive
# on every arrival, with no bound on the number or size of excursions.
A = [(s, x, y) for s in (-1, 1) for x, y in ((2, 5), (5, 2))]
B = A + [(s, 2, 2) for s in (-1, 1)]
C = [(s, x, y) for s in (-1, 1) for x in (0, 1, 2, 5) for y in (0, 1, 2, 5)]

def expanded_mask_check(n, w):
    from pysat.solvers import Solver
    m = len(w)
    rows = [[s*(x if i == 0 else y if i == 1 else 1)
             for s, x, y in w] for i in range(n)]
    clauses = [[1]]
    last = 1+n*m
    def bit(i, t):
        return 2+i*m+t
    for t in range(m):
        vs = [bit(i, t) for i in range(n)]
        clauses.append(vs)
        clauses.extend([-a, -b] for a, b in combinations(vs, 2))
    widths = []
    for i, row in enumerate(rows):
        totals = [0]
        for u in row:
            totals.append(totals[-1]+u)
        @lru_cache(None)
        def accept(t, own, r):
            nonlocal last
            if n*(own+r) < totals[t]:
                return -1
            if t == m:
                return 1
            u = row[t]
            lo = accept(t+1, own, max(r, u))
            hi = accept(t+1, own+u, max(r, -u))
            if lo == hi:
                return lo
            last += 1
            v, b = last, bit(i, t)
            clauses.extend(([-v, b, lo], [-v, -b, hi]))
            return v
        clauses.append([accept(0, 0, 0)])
        widths.append(accept.cache_info().currsize)
        accept.cache_clear()
    with Solver(bootstrap_with=clauses) as solver:
        sat = solver.solve()
    print("EXPANDED MASK TEST", "SAT" if sat else "UNSAT",
          "row mask diagram sizes", widths, "variables", last,
          "clauses", len(clauses), "rows", rows, flush=True)
    return sat

def run(n, alphabet, seconds, ref_limit):
    k = n-2
    dim = k+4
    # First k coordinates: sorted (descending) actual unit-agent deficits
    # S-n*b_i, with pool goods assigned to a minimum-count member, chores
    # to a maximum-count member. D<=n is exactly the unit repair test.
    # Last four coordinates: D1,Q1,D2,Q2 with Qi=Di-n*Ri. All minimized.
    root = ((0,)*dim,)
    end = monotonic()+seconds

    @lru_cache(12000)
    def unit_step(ds, s):
        outside = tuple(d+s for d in ds)
        idx = 0 if s > 0 else k-1
        z = list(outside)
        z[idx] -= n*s
        return outside, tuple(sorted(z, reverse=True))

    def indices(F):
        # For each coordinate, prefix bitsets of states having coordinate <= v.
        ix = []
        for j in range(dim):
            groups = {}
            for i, z in enumerate(F):
                v = z[j]
                groups[v] = groups.get(v, 0) | 1 << i
            lo, hi = min(groups), max(groups)
            cum, arr = 0, []
            for v in range(lo, hi+1):
                cum |= groups.get(v, 0)
                arr.append(cum)
            ix.append((lo, hi, arr))
        return ix

    def witness(ix, z, bits):
        for (lo, hi, arr), v in zip(ix, z):
            if v < lo:
                return 0
            if v < hi:
                bits &= arr[v-lo]
                if not bits:
                    return 0
        return bits

    def pareto(out):
        F = sorted(out)
        if len(F) < 2:
            return tuple(F)
        ix = indices(F)
        return tuple(z for i, z in enumerate(F)
                     if not witness(ix, z, (1 << i)-1))

    def advance(F, col):
        s, a, b = col
        x, y = s*a, s*b
        out = set()
        for z in F:
            u, p = unit_step(z[:k], s)
            d, q, e, h = z[k:]
            # If inc is the deficit increment and w the new available repair,
            # Q' = min(Q+inc, D+inc-n*w). Zero repair is always an option.
            do = d+x
            qo = min(q+x, do-n*max(0, x))
            di = d-(n-1)*x
            qi = min(q-(n-1)*x, di-n*max(0, -x))
            eo = e+y
            ho = min(h+y, eo-n*max(0, y))
            ei = e-(n-1)*y
            hi = min(h-(n-1)*y, ei-n*max(0, -y))
            if p[0] <= n and qo <= 0 and ho <= 0:
                out.add(p+(do, qo, eo, ho))
            if u[0] <= n:
                if qi <= 0 and ho <= 0:
                    out.add(u+(di, qi, eo, ho))
                if qo <= 0 and hi <= 0:
                    out.add(u+(do, qo, ei, hi))
        return pareto(out)

    # A reference can be reused even at another signed-count residue: the
    # sorted unit-deficit coordinates make both feasibility and each fixed
    # recipient transition monotone without a shared-residue assumption.
    # Replacing a reference by a harder one it covers is safe by transitivity.
    refs = {}
    queue = deque()
    next_id = 0
    def membership(F):
        ix = indices(F)
        all_bits = (1 << len(F))-1
        @lru_cache(4096)
        def holds(z):
            return bool(witness(ix, z, all_bits))
        return holds
    def insert(F, w):
        nonlocal next_id
        R = tuple(sorted(F, key=lambda z: (sum(z), z)))
        refs[next_id] = (R, membership(R), w)
        queue.append(next_id)
        next_id += 1

    insert(root, ())
    count = Counter()
    done_depth = -1
    maxword = 0
    while queue and monotonic() < end and len(refs) < ref_limit:
        i = queue.popleft()
        if i not in refs:
            continue
        F, _, w = refs[i]
        done_depth = max(done_depth, len(w)-1)
        for col in alphabet:
            T = advance(F, col)
            count["transitions"] += 1
            maxword = max(maxword, len(w)+1)
            if not T:
                word = w+(col,)
                print("EMPTY", n, word, flush=True)
                assert not expanded_mask_check(n, word)
                raise SystemExit
            count["peak_states"] = max(count["peak_states"], len(T))
            holds = membership(T)
            # If T covers some reference, the reference simulates the future.
            if any(all(holds(z) for z in R) for R, _, _ in refs.values()):
                continue
            word = w+(col,)
            Rnew = tuple(sorted(T, key=lambda z: (sum(z), z)))
            retire = [j for j, (_, oldholds, _) in refs.items()
                      if all(oldholds(z) for z in Rnew)]
            for j in retire:
                refs.pop(j)
            count["retired"] += len(retire)
            insert(T, word)
            if i in retire:
                break
    active_pending = sum(i in refs for i in queue)
    print("n", n, "alphabet", len(alphabet),
          "CLOSED" if not active_pending else "partial",
          "generated", next_id, "active", len(refs), "pending", active_pending,
          "shortest pending reference",
          min((len(refs[i][2]) for i in queue if i in refs), default=None),
          "max word tested", maxword, dict(count), flush=True)
    for _, holds, _ in refs.values():
        holds.cache_clear()
    unit_step.cache_clear()

for n in (4, 5, 6):
    for alphabet, seconds in ((A, 25), (B, 25), (C, 32)):
        run(n, alphabet, seconds, 2200)
```
