```python
from itertools import product
from math import gcd, comb
from time import monotonic
import numpy as np

def search(n):
    L, W, N = n//3, 2*n, 2*n*n
    G = list(product(range(n), repeat=2))
    def mate(x,y):
        return ((1-x)%n, -y%n)
    reps = [(x,y) for x,y in G if (x,y) < mate(x,y)]
    pid = {p:i for i,(x,y) in enumerate(reps) for p in ((x,y),mate(x,y))}
    flag = [1 << pid[p] for p in G]
    def bits(m):
        while m:
            t = m & -m
            yield t.bit_length()-1
            m ^= t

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
    deltas = [(2*x-1,y) for x,y in reps]
    def extend(b,m):
        for i in bits(m):
            x,y = deltas[i]
            b |= shift(b,x,y) | shift(b,-x,-y)
        return b

    # Enumerate all starts and steps. Reversing the progression, or
    # reflecting and reversing it, does not change its reflection-pair mask.
    blocks = {}
    for a,b in G:
        if (a,b) > (-a%n,-b%n) or n//gcd(a,b,n) < L:
            continue
        off = [(j*a%n,j*b%n) for j in range(L)]
        dx,dy = off[-1]
        for x,y in G:
            if (x,y) > ((1-x-dx)%n,(-y-dy)%n):
                continue
            m = 0
            for u,v in off:
                m |= flag[((x+u)%n)*n+(y+v)%n]
            if m.bit_count() == L and m not in blocks:
                blocks[m] = (x,y,a,b)

    M,H,T = [],[],[]
    for m in blocks:
        h = extend(1,m)
        if not (h >> n & 1):
            M.append(m)
            H.append(h)
            T.append(shift(h,n,0))
    maps = [lambda x,y:(x+y,y), lambda x,y:(x,y+2*x-1),
            lambda x,y:(x+n//2,y), lambda x,y:(x,y+n//2)]
    units = {1}
    for u in range(2,n):
        if gcd(n,u) != 1 or u in units:
            continue
        powers = {1}
        v = u
        while v not in powers:
            powers.add(v)
            v = v*u % n
        units = {a*b%n for a in units for b in powers}
        maps.extend([lambda x,y,u=u:(u*x+(1-u)//2,y),
                     lambda x,y,u=u:(x,u*y)])
    perms = []
    for f in maps:
        perm = []
        for x,y in reps:
            a,b = f(x,y)
            perm.append(flag[(a%n)*n+b%n])
        assert len(set(perm)) == len(reps)
        perms.append(perm)
    def orbit(m):
        seen, stack = {m}, [m]
        while stack:
            inds = tuple(bits(stack.pop()))
            for perm in perms:
                q = sum(perm[i] for i in inds)
                if q not in seen:
                    seen.add(q)
                    stack.append(q)
        return seen

    touched, anchors = set(), []
    for i,m in enumerate(M):
        if m not in touched:
            anchors.append(i)
            touched.update(orbit(m))
            x,y,a,b = blocks[m]
            prof = 0
            for s in range(-L,L+1):
                q,r = divmod(L+s,2)
                lo = q*(q-1)+r*q-L*(L-1)//2
                hi = s*(L-1)-lo
                for t in range(lo,hi+1):
                    prof |= 1 << ((s*(2*x-1)+2*t*a)%W + W*((s*y+t*b)%n))
            assert prof == H[i]
    assert touched == set(M)
    print("n",n,"all_AP_blocks",len(blocks),"individually_viable",len(M),
          "anchor_orbits",len(anchors),flush=True)
    del blocks,touched

    survivors,stats = set(),[]
    def record(m,h):
        orb = orbit(m)
        survivors.update(orb)
        core = {p for p in G if flag[p[0]*n+p[1]] & m}
        assert len(core) == 2*n and not (h >> n & 1)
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
                print("COUNTEREXAMPLE n",n,"A",sorted(core | {(x,y)}),
                      "exact_n_point_zero_sum_count",c+dp[n,0,0],flush=True)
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

    peak = 0
    for i in anchors:
        m,h = M[i],H[i]
        js = [j for j in range(len(M)) if not (m & M[j] or h & T[j])]
        E = len(js)
        peak = max(peak,E)
        if E < 2:
            continue
        # A local inverted index: kill[q] lists exactly those third blocks
        # whose support translated by the target contains state q.
        nb = (N+7)//8
        data = np.frombuffer(b"".join(T[j].to_bytes(nb,"little") for j in js),
                             dtype=np.uint8).reshape(E,nb)
        packed = np.packbits(np.unpackbits(data,axis=1,bitorder="little")[:,:N].T,
                             axis=1,bitorder="little")
        kill = [int.from_bytes(r.tobytes(),"little") for r in packed]
        order = sorted((q for q in range(N) if kill[q]),
                       key=lambda q:-kill[q].bit_count())
        after = (1 << E)-1
        for u,j in enumerate(js[:-1]):
            after ^= 1 << u
            ab = extend(h,M[j])
            assert not (ab >> n & 1)
            live = after
            if live.bit_count() > 20:
                for q in order:
                    if ab >> q & 1:
                        live &= ~kill[q]
                        if live.bit_count() <= 20:
                            break
            for v in bits(live):
                k = js[v]
                if M[j] & M[k] or ab & T[k]:
                    continue
                coremask = m | M[j] | M[k]
                if coremask not in survivors:
                    record(coremask,extend(ab,M[k]))
    print("n",n,"max_eligible_second_blocks",peak,
          "distinct_e0_free_cores",len(survivors),
          "outside_extensions",len(survivors)*(n*n-2*n),"uncovered",0,
          "orbits_(size,two_rows,min_zero_count,max_zero_count)",stats,flush=True)

start = monotonic()
for n in (18,24,30):
    if n == 30 and monotonic()-start > 85:
        break
    search(n)
```
