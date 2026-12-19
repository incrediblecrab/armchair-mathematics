```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def host(seed):
    rng = Random(seed)
    F = [tuple(range(9)), tuple(reversed(range(9)))]
    moves = []
    for h in range(1,8):
        n = 7*h+2
        occ = [[] for _ in range(n)]
        for f,face in enumerate(F):
            for i,v in enumerate(face):
                occ[v].append((f,i))
        ys = [v for v in range(n) if len(occ[v]) == 2]
        if seed%4 == 0 and h > 1:
            ys = [v for v in ys if v >= n-6]
        elif seed%4 == 1:
            def fresh(v):
                f,i = occ[v][0]
                return sum(len(occ[F[f][(i+j)%9]]) == 2 for j in (-1,1))
            top = max(map(fresh,ys))
            ys = [v for v in ys if fresh(v) == top]
        y = rng.choice(ys)
        f,i = rng.choice(occ[y])
        face = F[f]
        path = (y,)+tuple(range(n+1,n+7))+(n,)
        F[f] = face[:i]+(n,)+face[i+1:]
        F.extend([(face[i-1],)+path,(face[(i+1)%9],)+path[::-1]])
        moves.append((y,f))
    adj = [0]*58
    for face in F:
        for i,v in enumerate(face):
            adj[v] |= 1<<face[i-1] | 1<<face[(i+1)%9]
    return F,adj,moves

def boundary(F,x):
    arcs = {}
    for face in F:
        if x in face:
            i = face.index(x)
            p = face[i+1:]+face[:i]
            assert p[0] not in arcs
            arcs[p[0]] = p
    start = v = min(arcs)
    out = []
    while arcs:
        p = arcs.pop(v)
        out.extend(p[:-1])
        v = p[-1]
    assert v == start
    return tuple(out)

def oracle(adj):
    @lru_cache(None)
    def a(s):
        if not s:
            return 0
        high = -1
        for v in bits(s):
            k = (s & adj[v]).bit_count()
            if k < 2:
                return 1+a(s & ~((1<<v)|adj[v]))
            if k > high:
                high,pivot = k,v
        comp = front = s & -s
        while front:
            t = 0
            for v in bits(front):
                t |= adj[v]
            front = t & s & ~comp
            comp |= front
        if s != comp:
            return a(comp)+a(s^comp)
        if high == 2:
            return s.bit_count()//2
        t = s ^ (1<<pivot)
        return max(a(t),1+a(t & ~adj[pivot]))
    return a

def frontiers(H,u,k):
    L = [1<<u]
    for _ in range(k):
        t = 0
        for v in bits(L[-1]):
            t |= H[v]
        L.append(t)
    return L

def add(H,u,v):
    H[u] |= 1<<v
    H[v] |= 1<<u

def edge(u,v):
    return min(u,v),max(u,v)

def odd_girth(H,full):
    for g in range(3,full.bit_count()+1,2):
        if any(frontiers(H,u,g)[-1] & (1<<u) for u in bits(full)):
            return g
    return None

stats = Counter()
by_deg = {}
hist = Counter()
start = monotonic()
deadline = start+225
def test(seed,F,G,moves,x):
    H = G.copy()
    for u in bits(H[x]):
        H[u] &= ~(1<<x)
    H[x] = 0
    full = ((1<<58)-1) ^ (1<<x)
    degree = G[x].bit_count()
    row = by_deg.setdefault(degree,Counter())
    row["punctures"] += 1
    # Above this lower bound, no completion is among the core exclusions.
    if sum(s.bit_count() >= 3 for s in H) <= 14:
        row["conservatively_skipped"] += 1
        return
    R = boundary(F,x)
    assert len(R) == 7*degree
    if len(set(R)) < len(R):
        row["nonsimple_walk"] += 1
    locations = []
    endpoints = []
    far = {u:frontiers(H,u,6)[-1] for u in set(R)}
    superH = H.copy()
    for i,j in combinations(range(len(R)),2):
        u,v = R[i],R[j]
        if u != v and not (H[u]|far[u]) & (1<<v):
            locations.append((i,j))
            endpoints.append(edge(u,v))
            add(superH,u,v)
    a = oracle(superH)
    bound = a(full)
    a.cache_clear()
    hist[degree,bound] += 1
    assert bound <= 25
    if bound == 25:
        row["universal_survivor"] += 1
        return
    # A variable is an actual edge AND a choice of its two boundary corners.
    # This includes legal arcs across a slit, not just simple-rim punctures.
    with Solver(name="g4") as S:
        for h,(i,j) in enumerate(locations):
            for l in range(h):
                p,q = locations[l]
                if endpoints[h]==endpoints[l] or i<p<j<q or p<i<q<j:
                    S.add_clause([-1-h,-1-l])
        rounds = 0
        while rounds < 500 and monotonic() < deadline:
            if not S.solve():
                row["exact_unsat"] += 1
                return
            rounds += 1
            stats["SAT_models"] += 1
            T = H.copy()
            chosen = {}
            for var in S.get_model() or []:
                if var <= 0:
                    continue
                u,v = endpoints[var-1]
                L = frontiers(T,u,6)
                if L[-1] & (1<<v):
                    bad = {var}
                    w = v
                    for t in range(5,-1,-1):
                        z = next(bits(L[t] & T[w]))
                        old = chosen.get(edge(w,z))
                        if old is not None:
                            bad.add(old)
                        w = z
                    assert w == u
                    S.add_clause([-b for b in bad])
                    stats["odd_walk_cuts"] += 1
                    break
                chosen[u,v] = var
                add(T,u,v)
            else:
                a = oracle(T)
                A = a(full)
                if A <= 24:
                    og = odd_girth(T,full)
                    assert og is not None and og >= 9
                    print("CANDIDATE depth=8 seed,moves,deleted:",seed,moves,x,
                          "rim:",R,"chords with corners:",
                          [(e,locations[b-1]) for e,b in chosen.items()],
                          "n,A,odd_girth,score:",57,A,og,171-7*A,flush=True)
                    a.cache_clear()
                    return True
                # Recover an independent set in the post-deletion graph with
                # current chords; each future solution must hit this set.
                I,s = 0,full
                while s and I.bit_count()<25:
                    u = (s & -s).bit_length()-1
                    t = s & ~(1<<u)
                    if 1+a(t & ~T[u]) == a(s):
                        I |= 1<<u
                        s = t & ~T[u]
                    else:
                        s = t
                assert I.bit_count()==25 and not any(T[u]&I for u in bits(I))
                a.cache_clear()
                S.add_clause([h+1 for h,(u,v) in enumerate(endpoints)
                              if I & (1<<u) and I & (1<<v)])
                stats["trace_cuts"] += 1
        row["unfinished"] += 1

stop = False
for seed in range(128):
    F,G,moves = host(seed)
    for x,s in enumerate(G):
        if s.bit_count() <= 2:
            continue
        if monotonic() >= deadline or test(seed,F,G,moves,x):
            stop = True
            break
    if stop:
        break
    stats["complete_hosts"] += 1
print("by removed degree:",{k:dict(v) for k,v in sorted(by_deg.items())})
print("alpha after ALL individually admissible chords, including crossings:",sorted(hist.items()))
print("solver:",dict(stats))
```
