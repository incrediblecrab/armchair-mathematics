```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def cycle(n):
    return [(1 << ((i-1) % n)) | (1 << ((i+1) % n)) for i in range(n)]

def edge(A, u, v):
    A[u] |= 1 << v
    A[v] |= 1 << u

def component(A, S):
    seen = front = S & -S
    while front:
        nxt = 0
        for u in bits(front):
            nxt |= A[u]
        front = nxt & S & ~seen
        seen |= front
    return seen

def path(A, k):
    full = (1 << len(A)) - 1
    def dfs(p, avail):
        if len(p) == k:
            return p
        u = p[-1]
        cand = A[u] & avail
        for v in bits(cand):
            q = dfs(p + (v,), avail & ~A[u])
            if q:
                return q
    for v in range(len(A)):
        q = dfs((v,), full ^ (1 << v))
        if q:
            return q
    return ()

def has_bad_component(A, S):
    while S:
        R = component(A, S)
        S ^= R
        while R & (R-1):
            for u in bits(R):
                Nu = (A[u] | (1 << u)) & R
                if any(not (Nu & ~(A[v] | (1 << v))) for v in bits(Nu ^ (1 << u))):
                    R ^= 1 << u
                    break
            else:
                return True
    return False

def trap(A):
    n = len(A)
    full = (1 << n) - 1
    N = [z | (1 << i) for i,z in enumerate(A)]
    places = list(combinations_with_replacement(range(n), 3))
    ix = {p:i for i,p in enumerate(places)}
    moves = [sorted({ix[tuple(sorted(q))] for q in product(*(bits(N[v]) for v in p))})
             for p in places]
    T = [full & ~(N[i] | N[j] | N[k]) for i,j,k in places]
    while True:
        @lru_cache(None)
        def replies(mask):
            z = 0
            for r in bits(mask):
                z |= N[r]
            return z
        D = [replies(mask) for mask in T]
        U = T.copy()
        for i in range(len(T)):
            for j in moves[i]:
                U[i] &= D[j]
                if not U[i]:
                    break
        if T == U:
            return places, T
        T = U

def seeds(h):
    left = (1,3,4)
    seen = bytearray(1 << (3*h))
    swap = lambda t: (t & 1) | ((t & 2) << 1) | ((t & 4) >> 1)
    for code in range(len(seen)):
        if seen[code]:
            continue
        w = tuple((code >> (3*i)) & 7 for i in range(h))
        orb = {sum(t[(s+d*i) % h] << (3*i) for i in range(h))
               for t in (w, tuple(map(swap,w))) for d in (-1,1) for s in range(h)}
        for j in orb:
            seen[j] = 1
        A = cycle(5) + [z << 5 for z in cycle(h)]
        for j,t in enumerate(w,5):
            for i in bits(t):
                edge(A, left[i], j)
        yield A, len(orb)

@lru_cache(None)
def extension_hole(h, safe, x_to_h):
    # Does H[safe] plus the new vertex contain a hole?
    F = cycle(h) + [0]
    for j in bits(x_to_h):
        edge(F, j, h)
    for k in range(4, min(6, safe.bit_count()+1)+1):
        for Q in combinations([*bits(safe), h], k):
            S = sum(1 << v for v in Q)
            if all((F[v] & S).bit_count() == 2 for v in Q) and component(F,S) == S:
                return True
    return False

pairs = [(i,(i+2)%5) for i in range(5)]
def finish(A, stats):
    n = len(A)
    full = (1 << n)-1
    if component(A,full) != full:
        return
    stats["connected_after_five_holes"] += 1
    if not path(A,5):
        return
    stats["also_P5"] += 1
    q = path(A,6)
    if q:
        stats["P6_cut"] += 1
        return q
    stats["P6_free"] += 1
    for a,b in combinations(range(n),2):
        R = full & ~(A[a] | A[b] | (1<<a) | (1<<b))
        if not has_bad_component(A,R):
            stats["guard_win"] += 1
            return
    places,T = trap(A)
    stats["trap_tested"] += 1
    stats["four_cop_lower_bounds"] += int(all(T))
    if all(T):
        print("COUNTEREXAMPLE adjacency masks:", A, "P5:",path(A,5),
              "trap masks in lexicographic multiset order:", T, flush=True)

surv = {}
for h in (4,5,6):
    tally = Counter()
    surv[h] = []
    for A,weight in seeds(h):
        tally["orbits"] += 1
        tally["labelled"] += weight
        if not path(A,6):
            tally["P6_free_orbits"] += 1
            tally["P6_free_labelled"] += weight
            surv[h].append(A)
    assert tally["labelled"] == 8**h
    assert any(not any(z >> 5 for z in A[:5]) for A in surv[h])
    print("seed",h,dict(tally),flush=True)

for n in range(9,13):
    for h in (4,5,6):
        base = 5+h
        if n-base not in (0,1):
            continue
        stats = Counter()
        fullH = (1<<h)-1
        for A in surv[h]:
            safe = [fullH & ~((A[a] | A[b]) >> 5) for a,b in pairs]
            if n == base:
                stats["tried"] += 1
                if all(s == fullH for s in safe):
                    stats["five_holes"] += 1
                    finish(A,stats)
                continue
            # Every mask is allowed. Only explicit P6s give reusable path cuts.
            stats["tried"] += 1 << base
            forbidden = bytearray(1 << base)
            for xH in range(1<<h):
                if any(s != fullH and not extension_hole(h,s,xH) for s in safe):
                    continue
                banned = 0
                for (a,b),s in zip(pairs,safe):
                    if s != fullH:
                        banned |= (1<<a) | (1<<b)
                for xC in range(32):
                    if xC & banned:
                        continue
                    m = (xH<<5) | xC
                    stats["five_holes"] += 1
                    if forbidden[m]:
                        stats["prior_P6_cut"] += 1
                        continue
                    B = A[:] + [0]
                    for v in bits(m):
                        edge(B,v,base)
                    q = finish(B,stats)
                    if q:
                        assert base in q
                        fixed = sum(1<<v for v in q if v != base)
                        free = ((1<<base)-1) ^ fixed
                        t = free
                        while True:
                            forbidden[(m & fixed) | t] = 1
                            if not t:
                                break
                            t = (t-1) & free
        print("order",n,"H",h,"extras",n-base,dict(stats),flush=True)
```
