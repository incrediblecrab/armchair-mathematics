```python
from itertools import combinations_with_replacement, permutations
from functools import reduce
from operator import xor
from collections import Counter
import numpy as np

def xs(v):
    return reduce(xor, v, 0)

def packet_reps(r):
    t, n = r-2, 2*r-1
    V = range(1 << t)
    maps = []
    for b in permutations(range(1,1 << t), t):
        m = tuple(xs(b[i] for i in range(t) if v >> i & 1) for v in V)
        if len(set(m)) == len(V):
            maps.append(m)
    seen = set()
    for tail in combinations_with_replacement(range(1 << r), t):
        cols = [0]*n
        for j,v in enumerate(tail):
            for i in range(r):
                cols[1+i] |= ((v >> i) & 1) << j
            cols[0] |= (1 - (v.bit_count() & 1)) << j
            cols[r+1+j] = 1 << j
        h = tuple(cols.count(v) for v in V)
        if h not in seen:
            seen.update(tuple(h[i] for i in m) for m in maps)
            a = (0,) + tuple(1 << i for i in range(r)) + tail
            x = xs(a)
            yield tuple(v ^ x for v in a)

def packet_lifts(r,w):
    n, Q = len(w), 1 << r
    full = (1 << Q)-1
    # An affine map g -> g+2(M*g+b) sets the high bits of
    # the first r+1 affinely independent packet values to zero.
    codes = np.arange(Q**(r-2),dtype=np.uint32)
    free = [(codes >> (r*j)) & (Q-1) for j in range(r-2)]
    restricted = [set() for _ in range(n+1)]
    relations = []
    for a in range(1 << n):
        lo = hi = 0
        for i,v in enumerate(w):
            if a >> i & 1:
                hi ^= lo & v
                lo ^= v
        restricted[a.bit_count()].add(lo)
        if lo == 0:
            idx = hi ^ np.zeros_like(codes)
            for j,f in enumerate(free):
                if a >> (r+1+j) & 1:
                    idx ^= f
            relations.append((a.bit_count(),idx))
    # ok[j] contains the permitted XORs of j central halves, i.e.
    # those that do NOT give a 4r-sum with any selection of packets.
    ok = [np.full(len(codes),full,dtype=np.uint32) for j in range(3)]
    for size,idx in relations:
        for j in range(3):
            s = size+j
            if s < 2 or s & 1:
                continue
            d = (s-2)//2
            masks = np.array([full ^ sum(1 << (z^v) for v in restricted[d])
                              for z in range(Q)],dtype=np.uint32)
            ok[j] &= masks[idx]
    bare = (ok[0] & 1) != 0
    one = bare & (ok[1] != 0)
    two = np.zeros(len(codes),dtype=bool)
    for u in range(Q):
        has_u = ((ok[1] >> u) & 1) != 0
        for v in range(u+1,Q):
            two |= has_u & (((ok[1] >> v) & (ok[2] >> (u^v)) & 1) != 0)
    two &= one
    return tuple(int(np.count_nonzero(m)) for m in (bare,one,two))

def count_indexed(r,w,noncentral,halves):
    Q = 1 << r
    terms = [(v,0) for v in w for _ in range(3)]
    terms += [(v,0) for v in noncentral]+[(0,h) for h in halves]
    L = 4*r
    assert len(terms) == 7*r
    a = np.arange(Q*Q)
    lo, hi = a % Q, a // Q
    dp = np.zeros((L+1,Q*Q),dtype=np.uint64)
    dp[0,0] = 1
    for v,h in terms:
        dest = (lo^v) + Q*(hi^h^(lo&v))
        dp[1:,dest] += dp[:-1,:].copy()
    from math import comb
    assert int(dp[L].sum()) == comb(len(terms),L)
    return int(dp[L,0])

for r in (3,5):
    hist = Counter()
    print("r",r,"canonical packet parities : normalized packet lifts",
          "(no packet-only zero, can append 1 central, can append 2 central)")
    for w in packet_reps(r):
        c = packet_lifts(r,w)
        hist[c] += 1
        print(tuple(sorted(w)), c)
    print("total across orbit representatives:",
          tuple(sum(k[i]*v for k,v in hist.items()) for i in range(3)),flush=True)

for r,w,e,h in [
    (3,(3,5,6,7,7),(1,2,4,7),(0,1)),
    (3,(0,4,5,6,7),(4,5,6,7),(0,1)),
    (5,(15,23,27,29,30,31,31,31,31),(1,2,4,8,16,31),(0,1)),
    (5,(0,0,0,1,2,4,8,16,31),(1,2,4,8,16,31),(0,1))]:
    print("survives both original filters; zero-high packet and noncentral lifts:",
          r,w,"unrestricted indexed N =",count_indexed(r,w,e,h))
```
