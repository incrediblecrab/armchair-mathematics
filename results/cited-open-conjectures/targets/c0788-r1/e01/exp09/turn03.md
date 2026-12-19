```python
from itertools import product
from math import gcd, comb
import numpy as np

def search(n):
    # Six length-L progressions. Exhaust the full-coset case: all six
    # directions and starts are independent, with each step of order L.
    L = n // 6
    assert n == 6*L and L % 2 == 1
    G = list(product(range(n), repeat=2))
    def mate(p):
        return ((1-p[0]) % n, -p[1] % n)
    reps = [p for p in G if p < mate(p)]
    pid = {q:i for i,p in enumerate(reps) for q in (p,mate(p))}
    def bits(m):
        while m:
            t = m & -m
            yield t.bit_length()-1
            m ^= t

    W, N = 2*n, 2*n*n
    full = (1 << N)-1
    row = full // ((1 << W)-1)
    left = [row*((1 << (W-x))-1) for x in range(W)]
    def shift(b,x,y):
        x %= W
        k = W*(y % n)
        if x:
            m = left[x]
            b = ((b & m) << x) | ((b & (full ^ m)) >> (W-x))
        return (((b << k) & full) | (b >> (N-k))) if k else b
    pairshifts = [(2*x-1,y) for x,y in reps]
    def extend(b,inds):
        for i in inds:
            x,y = pairshifts[i]
            b |= shift(b,x,y) | shift(b,-x,-y)
        return b

    blocks = {}
    seen_dirs = set()
    for a,b in G:
        if n//gcd(a,b,n) != L:
            continue
        D = frozenset(((j*a)%n,(j*b)%n) for j in range(L))
        if D in seen_dirs:
            continue
        seen_dirs.add(D)
        for x,y in G:
            inds = {pid[((x+u)%n,(y+v)%n)] for u,v in D}
            if len(inds) != L:
                continue
            m = sum(1 << i for i in inds)
            if m in blocks:
                continue
            h = 0
            for s in range(-L,L+1):
                q,r = divmod(L+s,2)
                lo = q*(q-1)+r*q-L*(L-1)//2
                hi = s*(L-1)-lo
                for t in range(lo,min(hi+1,lo+L)):
                    h |= 1 << ((s*(2*x-1)+2*t*a)%W + W*((s*y+t*b)%n))
            assert h == extend(1,inds)
            blocks[m] = h

    M = [m for m,h in blocks.items() if not (h >> n & 1)]
    H = [blocks[m] for m in M]
    T = [shift(h,n,0) for h in H]
    I = [tuple(bits(m)) for m in M]
    B = len(M)
    idx = {m:i for i,m in enumerate(M)}
    flags = [1 << i for i in range(B)]
    ok = [0]*B
    for i in range(B):
        for j in range(i):
            if not (M[i] & M[j] or H[i] & T[j]):
                ok[i] |= flags[j]
                ok[j] |= flags[i]

    # These affine maps preserve the reflection involution and the AP family.
    maps = [lambda x,y:(x+y,y), lambda x,y:(x,y+2*x-1),
            lambda x,y:(x,-y), lambda x,y:(1-x,y),
            lambda x,y:(x+n//2,y), lambda x,y:(x,y+n//2)]
    perms, bperms = [], []
    for f in maps:
        perm = []
        for x,y in reps:
            a,b = f(x,y)
            perm.append(1 << pid[(a%n,b%n)])
        perms.append(perm)
        bp = [idx[sum(perm[i] for i in inds)] for inds in I]
        assert len(set(bp)) == B
        bperms.append(bp)

    survivors, stats = set(), []
    def record(m,h):
        if m in survivors:
            return
        assert m.bit_count() == n and not (h >> n & 1)
        orb, stack = {m}, [m]
        while stack:
            inds = tuple(bits(stack.pop()))
            for perm in perms:
                q = sum(perm[i] for i in inds)
                if q not in orb:
                    orb.add(q)
                    stack.append(q)
        survivors.update(orb)
        core = {p for p in G if m >> pid[p] & 1}
        assert len(core) == 2*n
        dp = np.zeros((n+1,n,n),dtype=object)
        dp[0,0,0] = 1
        for x,y in sorted(core):
            dp[1:] += np.roll(dp[:-1],(x,y),axis=(1,2))
        assert dp[n].sum() == comb(2*n,n) and dp[n,0,0] == 0
        assert dp[n-1].sum() == comb(2*n,n-1)
        counts = []
        for x,y in G:
            if (x,y) in core:
                continue
            c = dp[n-1,(-x)%n,(-y)%n]
            q = (1-n-2*x)%W + W*((-y)%n)
            assert bool(h >> q & 1) == bool(c)
            if not c:
                print("COUNTEREXAMPLE",n,"A",sorted(core | {(x,y)}),
                      "exact_n_point_zero_sum_count",dp[n,0,0]+c,flush=True)
                raise SystemExit
            counts.append(c)
        two_rows = False
        for a,b in G:
            if gcd(a,b,n) == 1:
                ys = {(a*x+b*y)%n for x,y in core}
                if len(ys) == 2 and gcd(max(ys)-min(ys),n) == 1:
                    two_rows = True
                    break
        stats.append((len(orb),two_rows,min(counts),max(counts)))

    def visit(m,h,choices,need):
        if choices.bit_count() < need:
            return
        live = 0
        for j in bits(choices):
            if not h & T[j]:
                if need == 1:
                    if m | M[j] not in survivors:
                        record(m | M[j],extend(h,I[j]))
                else:
                    live |= flags[j]
        if need == 1:
            return
        while live.bit_count() >= need:
            f = live & -live
            live ^= f
            j = f.bit_length()-1
            nxt = live & ok[j]
            if nxt.bit_count() >= need-1:
                visit(m | M[j],extend(h,I[j]),nxt,need-1)

    print("n",n,"order_L_directions",len(seen_dirs),"blocks",len(blocks),
          "viable_blocks",B,flush=True)
    anchors = 0
    for i in range(B):
        for j in range(i+1,B):
            if not ok[i] & flags[j]:
                continue
            anchors += 1
            visit(M[i] | M[j],extend(H[i],I[j]),ok[i] & ok[j],4)
            # Every six-block configuration using an edge in this orbit
            # has now been searched. Delete the entire orbit, not just (i,j).
            edges, stack = {(i,j)}, [(i,j)]
            while stack:
                a,b = stack.pop()
                for perm in bperms:
                    u,v = perm[a],perm[b]
                    e = (u,v) if u < v else (v,u)
                    if e not in edges:
                        edges.add(e)
                        stack.append(e)
            for a,b in edges:
                assert ok[a] & flags[b]
                ok[a] ^= flags[b]
                ok[b] ^= flags[a]
    assert not any(ok)
    print("n",n,"anchor_edge_orbits",anchors,"distinct_e0_free_cores",len(survivors),
          "outside_extensions",len(survivors)*(n*n-2*n),"uncovered",0,
          "orbits_(size,two_full_rows,min_zero_count,max_zero_count)",stats,flush=True)

for n in (6,18,30):
    search(n)
```
