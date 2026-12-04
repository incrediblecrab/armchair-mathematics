```python
from math import comb
from functools import lru_cache
from time import monotonic
import numpy as np

def test(x, y, p, q, target, seconds=125):
    start = monotonic()
    n = x + y + 4
    def I(m, t):
        d = m - (m-t) % 2
        return (1 << (m-d)) * sum(comb(d, j) for j in range((d+t)//2, d+1))
    products = [(I(m,p)*I(n-m,q), m) for m in range(p,n-q+1)]
    P = max(z for z,m in products)
    assert P+1 == target
    print("case", (n,p,q), "product", P, "splits", [m for z,m in products if z==P], flush=True)

    def verify(F):
        W = sum(comb(x,a)*comb(y,b) for a,b,s in F)
        lo, lz = n, n
        for i,(a,b,s) in enumerate(F):
            for c,d,t in F[:i+1]:
                ones = (s&t).bit_count()+max(0,a+c-x)+max(0,b+d-y)
                # For every actual pair, common zeros = n - rank1 - rank2 + common ones.
                zeros = n-a-b-s.bit_count()-c-d-t.bit_count()+ones
                lo, lz = min(lo,ones), min(lz,zeros)
        return W,lo,lz

    allv = [(a,b,s) for a in range(x+1) for b in range(y+1) for s in range(16)]
    prod = [(a,b,s) for a,b,s in allv
            if a+(s&3).bit_count() >= (x+2+p)//2
            and b+(s&12).bit_count() <= (y+2-q)//2]
    cert = verify(prod)
    assert cert == (P,p,q)
    print("product certificate: profiles, weight, min ones, min zeros", len(prod), *cert, flush=True)

    # Shifts among just the four distinguished bits preserve profile symmetry,
    # cardinality, and both pair conditions. An optimum may be left-shifted there.
    pop = int.bit_count
    down = [[t for t in range(16) if pop(t)==pop(s) and
             all(pop(t & ((1<<k)-1)) >= pop(s & ((1<<k)-1)) for k in range(1,5))]
            for s in range(16)]
    m1 = np.array([[min(pop(i&j) for i in down[s] for j in down[t]) for t in range(16)]
                   for s in range(16)], dtype=np.int8)
    m0 = np.array([[min(4-pop(i|j) for i in down[s] for j in down[t]) for t in range(16)]
                   for s in range(16)], dtype=np.int8)
    raw = sum(pop(s)+max(0,2*a-x)+max(0,2*b-y)>=p and
              4-pop(s)+max(0,x-2*a)+max(0,y-2*b)>=q for a,b,s in allv)
    v = [(a,b,s) for a,b,s in allv
         if m1[s,s]+max(0,2*a-x)+max(0,2*b-y)>=p and
            m0[s,s]+max(0,x-2*a)+max(0,y-2*b)>=q]
    a,b,s = np.array(v, dtype=np.int8).T
    A, B = a[:,None]+a-x, b[:,None]+b-y
    e1 = m1[s[:,None],s]+np.maximum(A,0)+np.maximum(B,0)<p
    e0 = m0[s[:,None],s]+np.maximum(-A,0)+np.maximum(-B,0)<q
    def bits(mat):
        return [int.from_bytes(r.tobytes(),"little") for r in np.packbits(mat,axis=1,bitorder="little")]
    g1,g0 = bits(e1),bits(e0)
    G = [u|z for u,z in zip(g1,g0)]
    N = len(v)
    full = (1<<N)-1
    w = [comb(x,a)*comb(y,b) for a,b,s in v]
    planes = [(1<<k,sum(1<<j for j,z in enumerate(w) if (z>>k)&1))
              for k in range(max(w).bit_length())]
    @lru_cache(maxsize=60000)
    def weight(mask):
        return sum(mult*(mask & plane).bit_count() for mult,plane in planes)
    print("self-compatible raw/shifted",raw,N,"shifted edges",sum(row.bit_count() for row in G)//2,
          "initial weight", weight(full),flush=True)

    # Both shores of each cut are completely joined by conflicts. An independent
    # set must omit one entire shore. Full-neighborhood cuts cover every edge.
    def cuts_for(live):
        ids = [i for i in range(N) if live>>i&1]
        neighborhoods = {row & live for i in ids for row in (g1[i],g0[i],G[i])}
        cuts = set()
        for R in neighborhoods:
            if not R: continue
            L = sum(1<<i for i in ids if G[i]&R == R)
            if L: cuts.add((min(L,R),max(L,R)))
        return sorted(cuts,key=lambda lr: (min(weight(lr[0]),weight(lr[1])),
                                            weight(lr[0])+weight(lr[1])),reverse=True)

    # Pack disjoint pieces of bicliques; each forces an integer weight loss.
    def upper(live, cuts):
        ub = weight(live)
        free = live
        for L,R in cuts:
            if ub < target or not free: break
            l,r = free&L,free&R
            if l and r:
                ub -= min(weight(l),weight(r))
                free ^= l|r
        return ub

    live = full
    for it in range(8):
        cuts = cuts_for(live)
        rootub = upper(live,cuts)
        print("reduction",it,"live",live.bit_count(),"cuts",len(cuts),"upper",rootub,flush=True)
        if rootub < target:
            print("EXACT INFEASIBLE", (n,p,q),flush=True)
            return
        drop = sum(1<<i for i in range(N) if live>>i&1 and upper(live & ~G[i],cuts)<target)
        if not drop: break
        live ^= drop
        if monotonic()-start > seconds*.55: break
    cuts = cuts_for(live)
    nodes = 0
    def solve(M):
        nonlocal nodes
        nodes += 1
        if nodes % 64 == 0 and monotonic()-start > seconds: raise TimeoutError
        if upper(M,cuts)<target: return None
        best, split = 0, None
        for L,R in cuts:
            if min(weight(L),weight(R))<=best: break
            l,r = M&L,M&R
            if not l or not r: continue
            wl,wr = weight(l),weight(r)
            if min(wl,wr)>best:
                best = min(wl,wr)
                split = (l,r) if wl<=wr else (r,l)
        if split is None:
            return M
        for shore in split:
            hit = solve(M ^ shore)
            if hit is not None: return hit
        return None

    try:
        hit = solve(live)
    except TimeoutError:
        print("UNRESOLVED", (n,p,q), "nodes",nodes,"remaining profiles",live.bit_count(),
              "upper",upper(live,cuts),flush=True)
        return
    if hit is None:
        print("EXACT INFEASIBLE", (n,p,q),"search nodes",nodes,flush=True)
    else:
        F = sorted({(a,b,t) for i,(a,b,s) in enumerate(v) if hit>>i&1 for t in down[s]})
        W,lo,lz = verify(F)
        assert W>=target and lo>=p and lz>=q
        print("HIT", (n,p,q),"weight/minima",W,lo,lz,"profiles",F,flush=True)

test(6,26,2,6,4305482710)
test(11,23,3,5,16944448081)
```
