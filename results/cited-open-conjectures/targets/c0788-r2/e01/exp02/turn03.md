```python
from itertools import combinations, permutations, product
from math import gcd, comb
import numpy as np

def unrestricted(n):
    # A successful (P,z) is equivalent to n distinct inverse pairs with
    # no odd zero signing: promote z to the last pair. z=0 cannot succeed.
    N = n*n
    U = (1 << N)-1
    xy = [(i % n, i // n) for i in range(N)]
    neg = [(-x % n) + n*(-y % n) for x,y in xy]
    pairs = [p for p in range(1,N) if p < neg[p]]
    primitive = {p for p in pairs if gcd(*xy[p],n) == 1}
    L = max(pairs)+1
    root = 1
    bits = [1 << p for p in range(N)]
    allpairs = sum(bits[p] for p in pairs)
    rows = U // ((1 << n)-1)
    low = [rows*((1 << x)-1) for x in range(n)]
    def shift(s,p):
        x,y = xy[p]
        if x:
            s = ((s << x) & (U ^ low[x])) | ((s >> (n-x)) & low[x])
        if y:
            q = n*y
            s = ((s << q) & U) | (s >> (N-q))
        return s

    def certificate(chosen):
        P,z = chosen[:-1], chosen[-1]
        A = P + tuple(neg[p] for p in P) + (z,)
        assert len(set(A)) == 2*n-1
        e,o = {0},set()
        def add(i,j):
            x,y = xy[i]
            u,v = xy[j]
            return (x+u)%n + n*((y+v)%n)
        for p in P:
            e,o = (e | {add(i,j) for i in o for j in (p,neg[p])},
                   o | {add(i,j) for i in e for j in (p,neg[p])})
        d = [{0}] + [set() for _ in range(n)]
        for p in A:
            for k in range(n,0,-1):
                d[k].update(add(i,p) for i in d[k-1])
        assert 0 not in o and neg[z] not in e and 0 not in d[n]
        print("COUNTEREXAMPLE n",n,"P",[xy[p] for p in P],"z",xy[z],
              "0 in O",0 in o,"-z in E",neg[z] in e,
              "|Sigma_n(A)|",len(d[n]),flush=True)
        raise SystemExit

    nodes = 0
    def search(chosen,e,o,avail,need,adj):
        nonlocal nodes
        nodes += 1
        avail &= ~e
        if avail.bit_count() < need:
            return
        if need == 1:
            certificate(chosen + ((avail & -avail).bit_length()-1,))
        # For a completion, any two new classes p,q must have p±q outside O.
        # Cover some vertices by need-1 independent sets of this compatibility
        # graph. Every completion must use at least one uncovered vertex.
        rem = avail
        for _ in range(need-1):
            layer = rem
            while layer:
                b = layer & -layer
                p = b.bit_length()-1
                rem ^= b
                layer ^= b
                layer &= (shift(o,p) | shift(o,neg[p]) | ~adj[p])
            if not rem:
                return
        while rem and avail.bit_count() >= need:
            b = rem & -rem
            p = b.bit_length()-1
            rem ^= b
            avail ^= b
            ee = e | shift(o,p) | shift(o,neg[p])
            oo = o | shift(e,p) | shift(e,neg[p])
            assert not oo & 1
            search(chosen+(p,),ee,oo,avail & adj[p],need-1,adj)

    search((),1,0,sum(bits[p] for p in pairs if p not in primitive),
           n,[allpairs]*L)

    # In the lexicographically least GL-image of a solution containing a
    # primitive pair, its smallest pair is root and its four smallest pairs
    # form the lexicographically least image of that four-pair seed.
    mats = [(a,b,c,d) for a,b,c,d in product(range(n),repeat=4)
            if gcd(a*d-b*c,n)==1 and a+n*c < neg[a+n*c]]
    a,b,c,d = np.asarray(mats,dtype=np.int32).T[:,:,None]
    x,y = np.asarray(xy[:L],dtype=np.int32).T
    im = (a*x+b*y)%n + n*((c*x+d*y)%n)
    perm = np.minimum(im,np.asarray(neg)[im]).astype(np.int16)
    toroot = [np.flatnonzero(perm[:,p] == root) for p in range(L)]
    table = np.zeros((L,L,L),dtype=np.int32)
    seeds = []
    for i,j,k in combinations(pairs[1:],3):
        if table[i,j,k]:
            continue
        s = (root,i,j,k)
        seeds.append(s)
        ix = np.concatenate([toroot[p] for p in s])
        images = np.sort(perm[np.ix_(ix,s)],axis=1)
        assert np.all(images[:,0]==root)
        for u,v,w in permutations(images[:,1:].T):
            table[u,v,w] = len(seeds)
    assert sum(np.count_nonzero(table[i,j,j+1:]) for i,j in combinations(pairs[1:],2)) == comb(len(pairs)-1,3)
    print("n",n,"canonical rooted four-pair seeds",len(seeds),flush=True)

    for rank,s in enumerate(seeds,1):
        _,i,j,k = s
        e,o = 1,0
        for p in s:
            e,o = (e | shift(o,p) | shift(o,neg[p]),
                   o | shift(e,p) | shift(e,neg[p]))
        if o & 1:
            continue
        # No four-pair subset of the minimal solution can have an image
        # earlier than s. Apply this to sets containing root and 1 or 2
        # of i,j,k. Omitting other symmetry constraints only adds work.
        valid = (table[i,j] >= rank) & (table[i,k] >= rank) & (table[j,k] >= rank)
        avail = sum(bits[p] for p in pairs if p > k and valid[p]) & ~e
        if avail.bit_count() < n-4:
            continue
        graph = (table[i] >= rank) & (table[j] >= rank) & (table[k] >= rank)
        adj = [int.from_bytes(row.tobytes(),'little')
               for row in np.packbits(graph,axis=1,bitorder='little')]
        search(s,e,o,avail,n-4,adj)
    print("EXHAUSTED n",n,"inverse classes",len(pairs),
          "n-pair sets covered",comb(len(pairs),n),
          "search nodes",nodes,"odd-zero-free n-pair sets",0,
          "successful unrestricted (P,z)",0,flush=True)

for n in (9,15):
    unrestricted(n)
```
