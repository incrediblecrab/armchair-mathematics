```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, deque
from random import Random
from time import monotonic

rng = Random(3281401)
X, Y = range(7), range(7, 14)
paths = [(0,7,1,8,2), (9,3,10,4), (11,5,12), (6,13)]
H = sorted((max(a,b), min(a,b)) for p in paths for a,b in zip(p,p[1:]))
assert len(H) == 10

def interior(rows, cols):
    @lru_cache(None)
    def fill(i, c):
        if i == 7:
            return () if not any(c) else None
        opts = list(combinations([j for j in X if j != i and c[j]], rows[i]))
        rng.shuffle(opts)
        for t in opts:
            d = tuple(c[j] - (j in t) for j in X)
            if any(d[j] > 6-i-int(j>i) for j in X):
                continue
            r = fill(i+1, d)
            if r is not None:
                return (t,) + r
        return None
    r = fill(0, tuple(cols))
    fill.cache_clear()
    return r

@lru_cache(None)
def board(n):
    sets = [()] + [(i,) for i in range(n)] + list(combinations(range(n), 2))
    full = (1 << len(sets))-1
    alive = [full]*n
    for i,s in enumerate(sets):
        for v in s:
            alive[v] ^= 1 << i
    left, roots = full, []
    for a in alive:
        roots.append(left & a)
        left &= ~a
    return sets, alive, roots

def flood(adj, seeds, alive, omit=None):
    seen = list(seeds)
    queue = deque(i for i,s in enumerate(seen) if s)
    pending = set(queue)
    while queue:
        u = queue.popleft()
        pending.remove(u)
        for v in adj[u]:
            if (u,v) == omit:
                continue
            add = seen[u] & alive[v] & ~seen[v]
            if add:
                seen[v] |= add
                if v not in pending:
                    queue.append(v)
                    pending.add(v)
    return seen

def strong(adj):
    _, alive, roots = board(len(adj))
    if flood(adj, roots, alive) != alive:
        return False
    rev = [[] for _ in adj]
    for u,row in enumerate(adj):
        for v in row:
            rev[v].append(u)
    return flood(rev, roots, alive) == alive

def witness(adj, u, v):
    sets, alive, _ = board(len(adj))
    seeds = [0]*len(adj)
    seeds[u] = alive[u]
    reachable = flood(adj, seeds, alive, (u,v))[v]
    bad = alive[u] & alive[v] & ~reachable
    if bad:
        return sets[(bad & -bad).bit_length()-1]
    return None

def parity_rejections(adj, e, signs, allbits):
    u,v = e
    queue = deque([(u,1<<u,0)])
    pp = []
    while queue and len(pp) < 70:
        a, visited, parity = queue.popleft()
        for b in adj[a]:
            if (a,b) == e or (visited >> b)&1:
                continue
            p = parity ^ signs.get((a,b),0)
            if b == v:
                pp.append((visited ^ (1<<u), allbits ^ p ^ signs[e]))
            else:
                queue.append((b,visited | (1<<b),p))
    rej = 0
    for i,(a,ma) in enumerate(pp):
        if not (ma & ~rej):
            continue
        for j in range(i):
            b,mb = pp[j]
            live = ma & mb & ~rej
            if a&b or not live:
                continue
            for k in range(j):
                c,mc = pp[k]
                if not ((a|b)&c):
                    rej |= live & mc
                    live &= ~rej
                    if not live:
                        break
    return rej

def lift(adj, switches):
    return [tuple(v + 14*(s ^ ((u,v) in switches)) for v in adj[u])
            for s in (0,1) for u in range(14)]

assert len(board(14)[0]) == 106 and len(board(28)[0]) == 407
start = monotonic()
bases = attempts = pruned_reps = strong_lifts = any_pruned = 0
hist, surviving_base_rows = Counter(), set()
best, record = -1, None
while bases < 256 and monotonic()-start < 235:
    attempts += 1
    M = tuple(sorted(zip(rng.sample(list(X),3),rng.sample(list(Y),3))))
    A = interior([3-sum(u==x for u,v in M) for x in X],
                 [4-sum(v==x for u,v in H) for x in X])
    B = interior([4-sum(u==y for u,v in H) for y in Y],
                 [3-sum(v==y for u,v in M) for y in Y])
    if A is None or B is None:
        continue
    E = set(H) | set(M) | {(i,j) for i in X for j in A[i]} | {
        (7+i,7+j) for i in X for j in B[i]}
    adj = [sorted(v for u,v in E if u==i) for i in range(14)]
    rows = tuple(sum(1<<v for v in r) for r in adj)
    if rows in surviving_base_rows or not strong(adj):
        continue
    surviving_base_rows.add(rows)
    bases += 1
    assert len(E)==49 and all(len(adj[x])==3 and sum(x in r for r in adj)==4 for x in X)
    assert all(len(adj[y])==4 and sum(y in r for r in adj)==3 for y in Y)
    switches = [frozenset((*m,h)) for m in combinations(M,2) for h in H]
    allbits = (1<<len(switches))-1
    signs = {e:sum(1<<i for i,t in enumerate(switches) if e in t) for e in E}
    reject = [parity_rejections(adj,e,signs,allbits) for e in H]
    for i,t in enumerate(switches):
        g = lift(adj,t)
        if not strong(g):
            continue
        strong_lifts += 1
        crit = []
        pcount = 0
        for (u,v),pr in zip(H,reject):
            w = v+14*((u,v) in t)
            if (pr>>i)&1:
                pcount += 1
                continue
            s = witness(g,u,w)
            if s is not None:
                crit.append((u,w,s))
        any_pruned += bool(pcount)
        pruned_reps += pcount
        assert next(h for h in H if h in t) in [(u,w%14) for u,w,s in crit]
        hist[len(crit)] += 1
        if len(crit)>best:
            best = len(crit)
            direct = [(u,w,s) for u,v in H for w in [v+14*((u,v) in t)]
                      for s in [witness(g,u,w)] if s is not None]
            assert crit == direct
            record = (rows,sorted(t),crit)
print("attempts, distinct strong bases, lifts, strong lifts:",attempts,bases,30*bases,strong_lifts)
print("strong lifts ruled out by base parity triples, orbit removabilities proved by triples:",any_pruned,pruned_reps)
print("exact critical-heavy-orbit histogram among strong lifts:",sorted(hist.items()))
print("best (base rows, crossed base arcs, critical lifted arcs with deleted-vertex sets):",record)
print("elapsed:",round(monotonic()-start,2))
```
