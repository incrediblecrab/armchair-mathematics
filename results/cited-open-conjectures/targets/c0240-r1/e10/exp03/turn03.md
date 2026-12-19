```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y-1) & x

def solve(n,D,anchor):
    H = list(dict.fromkeys(sum(1 << ((x+h)%n) for x in D) for h in range(n)))
    a = sum(1 << x for x in anchor)
    ac = [j for j,h in enumerate(H) if a & ~h == 0]
    assert len(ac) == 3
    pool = set().union(*(set(submasks(H[j])) for j in ac))
    point = [sum(1 << j for j,h in enumerate(H) if h>>x & 1) for x in range(n)]
    @lru_cache(None)
    def host(x):
        if not x:
            return (1 << len(H))-1
        b = x & -x
        return point[b.bit_length()-1] & host(x^b)
    cnt = Counter(host(x) for x in pool if host(x).bit_count() >= 3)
    parts = [[],[],[]]
    for m,w in sorted(cnt.items()):
        parts[next(i for i,j in enumerate(ac) if m>>j & 1)].append((m,w))
    A,B,C = sorted(parts,key=len)
    O = B+C
    nb, no = len(B), len(O)
    src, snk = no,no+1
    edges = ([(src,i,w) for i,(_,w) in enumerate(B)] +
             [(j,snk,w) for j,(_,w) in enumerate(C,nb)] +
             [(i,j,len(pool)+1) for i,(m,_) in enumerate(B)
              for j,(q,_) in enumerate(C,nb) if not m&q])
    u,v,w = zip(*edges)
    G = csr_matrix((np.array(w,dtype=np.int32),(u,v)),shape=(no+2,no+2))
    loc = {(i,int(G.indices[k])):k for i in range(no+2)
           for k in range(G.indptr[i],G.indptr[i+1])}
    pos = [loc[src,i] if i<nb else loc[i,snk] for i in range(no)]

    @lru_cache(None)
    def cut(r):
        total = 0
        for i,(_,w) in enumerate(O):
            t = w if r>>i & 1 else 0
            G.data[pos[i]] = t
            total += t
        if not r>>nb or not r & ((1<<nb)-1):
            return total,r
        f = maximum_flow(G,src,snk)
        res = G-f.flow
        res.eliminate_zeros()
        reach = set(breadth_first_order(res,src,return_predecessors=False))
        keep = sum(1<<i for i in bits(r) if (i in reach)==(i<nb))
        val = total-int(f.flow_value)
        assert val == sum(O[i][1] for i in bits(keep))
        return val,keep

    grouped = {}
    for m,w in A:
        conflict = sum(1<<i for i,(q,_) in enumerate(O) if not m&q)
        grouped.setdefault(conflict,[]).append((m,w))
    items = sorted(((c,sum(w for _,w in g),g) for c,g in grouped.items()),
                   key=lambda z:(-z[1],-z[0].bit_count(),z[0]))
    k = len(items)
    suffix = [0]*(k+1)
    for i in reversed(range(k)):
        suffix[i] = suffix[i+1]+items[i][1]
    full = (1<<no)-1
    best,win = -1,None
    nodes = 0
    seen = {}
    def search(i,gain,r):
        nonlocal best,win,nodes
        nodes += 1
        while i<k and not items[i][0]&r:
            gain += items[i][1]
            i += 1
        if seen.get((i,r),-1) >= gain:
            return
        seen[i,r] = gain
        val,q = cut(r)
        p = [j for j,(c,_,_) in enumerate(items) if not c&q]
        score = val+sum(items[j][1] for j in p)
        if score > best:
            best,win = score,(p,q)
        if gain+suffix[i]+val<=best or i==k:
            return
        c,w,_ = items[i]
        search(i+1,gain+w,r&~c)
        search(i+1,gain,r)
    search(0,0,full)
    p,q = win
    chosen = {m for j in p for m,_ in items[j][2]}|{O[i][0] for i in bits(q)}
    F = {x for x in pool if host(x) in chosen}
    assert a in F and len(F)==best and all(m&t for m in chosen for t in chosen)
    maxima = sorted(x for x in F if all(x|(1<<i) not in F for i in bits(((1<<n)-1)^x)))
    assert set().union(*(set(submasks(x)) for x in maxima))==F
    assert all(host(x|y) for i,x in enumerate(maxima) for y in maxima[:i+1])
    print("n,anchor,shifts,raw,filtered,part_dimensions,optimum,nodes,cuts,maximal_sizes:",
          n,anchor,ac,len(pool),sum(cnt.values()),list(map(len,(A,B,C))),
          best,nodes,cut.cache_info().misses,sorted(Counter(x.bit_count() for x in maxima).items()),
          flush=True)
    if best>1024:
        print("WIN n,D,maximal omissions,pair shifts:",n,D,maxima,
              [next(bits(host(x|y))) for i,x in enumerate(maxima) for y in maxima[:i+1]])

solve(59,(0,1,2,15,16,17,30,31,45,46),(1,2,16,17,30,31,45,46))
solve(59,(0,1,2,14,15,16,30,31,45,46),(1,2,15,16,31,46))
solve(25,(0,1,2,6,7,8,13,14,19,20),(0,1,6,7,13,14,19,20))

# Profile the exact pair-difference arrangement for extending this same
# three-host test beyond a cutoff in n. Coordinates: step and three starts.
P = [(t, int(j==1), int(j==2), int(j==3))
     for j,L in enumerate((3,3,2,2)) for t in range(L)]
Delta = {tuple(x-y for x,y in zip(p,q)) for p in P for q in P}
rows = {tuple(x-y for x,y in zip(p,q)) for p,q in combinations(Delta,2)}
rows = {min(r,tuple(-v for v in r)) for r in rows}
prim = {tuple(v//gcd(*r) for v in r) for r in rows}
print("distinct formal differences,character rows,primitive row directions:",
      len(Delta),len(rows),len(prim))
R = np.array(sorted(rows),dtype=np.int32)
ab = list(combinations(range(4),2))
i,j = np.triu_indices(len(R),1)
wed = np.column_stack([R[i,a]*R[j,b]-R[i,b]*R[j,a] for a,b in ab])
wed = np.unique(wed,axis=0)
dual = np.ascontiguousarray((wed[:,::-1]*[1,-1,1,1,-1,1]).T,dtype=np.int32)
detvals = set()
for p in range(0,len(wed),128):
    detvals.update(map(int,np.unique(np.abs(wed[p:p+128]@dual))))
print("absolute 4-row determinants (nonzero gives possible rigid ambient orders via divisors):",
      sorted(detvals))
U = np.array(sorted(prim),dtype=np.int32)
ijk = np.array(list(combinations(range(len(U)),3)),dtype=np.int32)
a,b,c = (U[ijk[:,j]] for j in range(3))
def det3(i,j,k):
    return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j]) -
            a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i]) +
            a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
norm = np.column_stack([(-1)**i*det3(*(j for j in range(4) if j!=i)) for i in range(4)])
g = np.gcd.reduce(np.abs(norm),axis=1)
norm = norm[g!=0]//g[g!=0,None]
norm *= np.sign(norm[np.arange(len(norm)),(norm!=0).argmax(axis=1)])[:,None]
print("distinct rational rank-three tangents",len(np.unique(norm,axis=0)),flush=True)
```
