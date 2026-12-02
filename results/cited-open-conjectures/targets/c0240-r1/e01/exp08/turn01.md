```python
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd
from operator import or_
from time import monotonic
from collections import Counter

class TimedOut(Exception):
    pass

def rotate(x, t, n):
    return ((x << t) | (x >> (n - t))) & ((1 << n) - 1)

def patterns(n):
    full = (1 << n) - 1
    seen = set()
    for b in range(1, full):
        if b in seen or b.bit_count() < 4:
            continue
        orbit = set()
        for u in range(1, n):
            if gcd(u, n) == 1:
                a = sum(1 << (u*i % n) for i in range(n) if b >> i & 1)
                orbit.update(rotate(a, t, n) for t in range(n))
        seen.update(orbit)
        h, a = min(((x & ~rotate(x, 1, n)).bit_count(), x) for x in orbit)
        if 2 <= h <= 4:
            yield h, a

def search(n, b, r, deadline):
    full = (1 << n) - 1
    shifts = [rotate(b, t, n) for t in range(n)]
    ds = sorted({full ^ s for s in shifts})
    d = n - b.bit_count()
    star = 1 << d

    # In complement coordinates each shrunken generator is an intersection
    # of translated complements. Enumerating distinct intersections merges
    # equivalent edge-label choices without imposing any incidence pattern.
    closed = {full}
    for v in ds:
        closed.update([u & v for u in closed])
    closed.discard(full)
    closed.difference_update(ds)  # A translate generator forces a star.
    closed.discard(0)             # Its branch is redundant with any other.
    C = sorted(closed, key=lambda x: (-x.bit_count(), x))
    signatures = [sum(1 << i for i,v in enumerate(ds) if x & ~v == 0) for x in C]

    @lru_cache(None)
    def cube(x):
        if not x:
            return 1
        p = x & -x
        v = cube(x ^ p)
        return v | (v << p)

    branch = [cube(x) for x in C]
    sizes = [1 << x.bit_count() for x in C]
    adj = {}
    def neighbors(i):
        if i not in adj:
            x, s = C[i], signatures[i]
            adj[i] = sum(1 << j for j,y in enumerate(C)
                         if s & signatures[j] and x & ~y and y & ~x)
        return adj[i]

    nodes = 0
    def dfs(chosen, members, count, cand, slots):
        nonlocal nodes
        nodes += 1
        if nodes % 128 == 0 and monotonic() >= deadline:
            raise TimedOut
        if count > star:
            return chosen
        if not slots or not cand:
            return None
        # Both the sum of the largest marginal gains and the union of all
        # available branches are exact-integer upper bounds.
        entries = []
        covered = members
        q = cand
        while q:
            bit = q & -q
            q ^= bit
            i = bit.bit_length() - 1
            g = (branch[i] & ~members).bit_count()
            if g:
                entries.append((g, i))
                covered |= branch[i]
        if covered.bit_count() <= star:
            return None
        entries.sort(reverse=True)
        if count + sum(g for g,i in entries[:slots]) <= star:
            return None
        for k, (g,i) in enumerate(entries):
            if count + sum(z for z,j in entries[k:k+slots]) <= star:
                break
            cand &= ~(1 << i)
            got = dfs(chosen+(i,), members | branch[i], count+g,
                      cand & neighbors(i), slots-1)
            if got is not None:
                return got
        return None

    for i,x in enumerate(C):
        if r*sizes[i] <= star:
            break
        if x != min(rotate(x,t,n) for t in range(n)):
            continue
        if monotonic() >= deadline:
            raise TimedOut
        cand = neighbors(i) & sum(1 << j for j,z in enumerate(sizes) if z <= sizes[i])
        got = dfs((i,), branch[i], sizes[i], cand, r-1)
        if got is None:
            continue
        raw = [full ^ C[j] for j in got]
        edge = [[None]*len(raw) for _ in raw]
        M = [0]*len(raw)
        for u,v in combinations(range(len(raw)),2):
            t = next(t for t,s in enumerate(shifts) if s & ~(raw[u]&raw[v]) == 0)
            edge[u][v] = edge[v][u] = t
            M[u] |= shifts[t]
            M[v] |= shifts[t]
        N = sum((-1)**(k+1) * (1 << (n-reduce(or_,J,0).bit_count()))
                for k in range(1,len(M)+1) for J in combinations(M,k))
        direct = sum(any(m & ~a == 0 for m in M) for a in range(full+1))
        assert N == direct and N > star
        return nodes, dict(n=n, B=[t for t in range(n) if b>>t&1],
                           edge=edge, generators=M, N=N, star=star)
    return nodes, None

end = monotonic()+235
for n in range(6,16):
    stats = Counter()
    pending = []
    cases = sorted(patterns(n), key=lambda hb:(n-hb[1].bit_count(), hb))
    for h,b in cases:
        if monotonic() >= end:
            break
        try:
            nodes, win = search(n,b,13 if h==2 else 7,min(end,monotonic()+2))
        except TimedOut:
            pending.append(b)
            continue
        stats[h] += 1
        stats["nodes"] += nodes
        if win:
            print("COUNTEREXAMPLE",win,flush=True)
            raise SystemExit
    print("n",n,"eligible affine classes",len(cases),"exhausted",dict(stats),
          "timed out",len(pending),"first unfinished masks",pending[:8],flush=True)
    if monotonic() >= end:
        break
```
