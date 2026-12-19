```python
from itertools import combinations, permutations
from math import gcd, comb
from time import monotonic
import numpy as np

def exhaustive(n, deadline):
    # Search n inverse pairs. An odd zero using the last pair is equivalent
    # to an even signing of the other pairs equal to either sign of z.
    N = n*n
    U = (1 << N)-1
    xy = [(i % n, i // n) for i in range(N)]
    neg = [(-x % n) + n*(-y % n) for x,y in xy]
    pairs = [p for p in range(1,N) if p < neg[p]]
    primitive = {p for p in pairs if gcd(*xy[p], n)==1}
    L = max(pairs)+1
    bit = [1 << i for i in range(N)]
    pool = sum(bit[p] for p in pairs)
    rows = U // ((1 << n)-1)
    lo = [rows*((1 << x)-1) for x in range(n)]
    hi = [U ^ v for v in lo]
    params = [(x,n-x,lo[x],hi[x],n*y,N-n*y) for x,y in xy]

    def shift(s,p):
        x,w,l,h,q,r = params[p]
        if x:
            s = ((s << x) & h) | ((s >> w) & l)
        return (((s << q) & U) | (s >> r)) if q else s

    def signed(s,p):
        return shift(s,p) | shift(s,neg[p])

    def certificate(chosen):
        P,z = chosen[:-1],chosen[-1]
        A = P + tuple(neg[p] for p in P) + (z,)
        assert len(set(A)) == 2*n-1
        def add(i,j):
            x,y = xy[i]
            u,v = xy[j]
            return (x+u)%n + n*((y+v)%n)
        e,o = {0},set()
        for p in P:
            e,o = (e | {add(i,j) for i in o for j in (p,neg[p])},
                   o | {add(i,j) for i in e for j in (p,neg[p])})
        d = [{0}] + [set() for _ in range(n)]
        for p in A:
            for k in range(n,0,-1):
                d[k].update(add(i,p) for i in d[k-1])
        assert 0 not in o and neg[z] not in e and 0 not in d[n]
        print("COUNTEREXAMPLE", n, "P", [xy[p] for p in P], "z", xy[z],
              "0 in O", 0 in o, "-z in E", neg[z] in e,
              "|Sigma_n(A)|",len(d[n]),flush=True)
        raise SystemExit

    nodes = 0
    def search(chosen,e,o,avail,need,adj):
        nonlocal nodes
        nodes += 1
        if nodes % 8192 == 0 and monotonic() > deadline:
            raise TimeoutError
        if avail.bit_count() < need:
            return
        if need == 1:
            certificate(chosen + ((avail & -avail).bit_length()-1,))
        rem = avail
        for _ in range(need-1):
            layer = rem
            while layer:
                b = layer & -layer
                p = b.bit_length()-1
                rem ^= b
                layer ^= b
                if layer:
                    layer &= signed(o,p) | ~adj[p]
            if not rem:
                return
        while rem and avail.bit_count() >= need:
            b = rem & -rem
            p = b.bit_length()-1
            rem ^= b
            avail ^= b
            ee = e | signed(o,p)
            nxt = avail & adj[p] & ~ee
            if nxt.bit_count() >= need-1:
                search(chosen+(p,),ee,o|signed(e,p),nxt,need-1,adj)

    search((),1,0,sum(bit[p] for p in pairs if p not in primitive),n,[pool]*L)
    print("n",n,"nonprimitive-only case exhausted",flush=True)

    # Build exactly the maps sending p to (1,0), up to simultaneous
    # negation. Their first rows solve ax+by=1, and their second rows
    # are precisely t*(-y,x) for units t. No full GL matrix table.
    units = np.array([t for t in range(n) if gcd(n,t)==1],dtype=np.int32)
    transforms = {}
    for p in primitive:
        x,y = xy[p]
        ab = [(a,b) for a in range(n) for b in range(n) if (a*x+b*y)%n==1]
        assert len(ab)==n
        a,b = np.repeat(np.array(ab,dtype=np.int32),len(units),axis=0).T
        t = np.tile(units,n)
        transforms[p] = (a[:,None],b[:,None],(-y*t)[:,None],(x*t)[:,None])
    xx,yy = np.array(xy,dtype=np.int32).T
    rep = np.minimum(np.arange(N),neg)
    table = np.zeros((L,L,L),dtype=np.uint16)
    seeds = []
    for i,j,k in combinations(pairs[1:],3):
        if table[i,j,k]:
            continue
        s = (1,i,j,k)
        seeds.append(s)
        rank = len(seeds)
        assert rank < 65536
        x,y = xx[list(s)],yy[list(s)]
        for p in s:
            if p not in transforms:
                continue
            a,b,c,d = transforms[p]
            image = np.sort(rep[(a*x+b*y)%n + n*((c*x+d*y)%n)],axis=1)
            assert np.all(image[:,0]==1)
            for u,v,w in permutations(image[:,1:].T):
                table[u,v,w] = rank
    assert np.count_nonzero(table) == 6*comb(len(pairs)-1,3)
    print("n",n,"canonical rooted four-pair seeds",len(seeds),flush=True)

    lastlog = monotonic()
    for rank,s in enumerate(seeds,1):
        try:
            if monotonic() > deadline:
                raise TimeoutError
            _,i,j,k = s
            e,o = 1,0
            for p in s:
                e,o = e | signed(o,p), o | signed(e,p)
            if o & 1:
                continue
            valid = (table[i,j]>=rank) & (table[i,k]>=rank) & (table[j,k]>=rank)
            avail = int.from_bytes(np.packbits(valid,bitorder="little").tobytes(),"little")
            avail &= pool & ~((bit[k]<<1)-1) & ~e
            if avail.bit_count() < n-4:
                continue
            graph = (table[i]>=rank) & (table[j]>=rank) & (table[k]>=rank)
            adj = [int.from_bytes(row.tobytes(),"little") for row in
                   np.packbits(graph,axis=1,bitorder="little")]
            search(s,e,o,avail,n-4,adj)
        except TimeoutError:
            print("PARTIAL n",n,"first unfinished seed",rank,"of",len(seeds),
                  "nodes",nodes,flush=True)
            return False
        if monotonic()-lastlog > 40:
            print("n",n,"finished seeds through",rank,"nodes",nodes,flush=True)
            lastlog = monotonic()
    print("EXHAUSTED n",n,"inverse classes",len(pairs),
          "n-pair sets covered",comb(len(pairs),n),"nodes",nodes,
          "odd-zero-free n-pair sets",0,"successful unrestricted (P,z)",0,flush=True)
    return True

deadline = monotonic()+267
if exhaustive(21,deadline) and monotonic()+35 < deadline:
    exhaustive(25,deadline)
```
