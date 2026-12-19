```python
from collections import Counter
from functools import cache
from itertools import product
from math import isqrt
import networkx as nx
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path

Q = 10**15

@cache
def w(k):
    return isqrt(Q*Q//k)

# A leaf at a previously unleafed degree-2 rim vertex increases R by
# at least gamma, since its two old neighbors still have degree >= 2.
gamma_lo = w(3) + 2*w(6) - Q
assert 3*gamma_lo > Q and 2*gamma_lo > Q//2
print("gamma = 1/sqrt(3)+2/sqrt(6)-1; certified numerator over",Q,":",gamma_lo)

# For an arc of length A with endpoint distance s, distances from either
# endpoint to any arc vertex are <= floor((A+s)/2) (use either endpoint).
# If L >= A+4 and A+L is even, this is at most r-2. Test the resulting
# forced-leaf certificate, including cases with L shorter than 2A.
tally = Counter()
for A in range(2,6):
    pool = [(i,j) for i in range(A+1) for j in range(i+2,A+1)]
    for L in sorted({A+4,2*A+A%2}):
        n = L+A
        for m in range(1,1<<len(pool)):
            arc = nx.path_graph(A+1)
            arc.add_edges_from(e for i,e in enumerate(pool) if m>>i&1)
            s = nx.shortest_path_length(arc,0,A)
            G = nx.cycle_graph(n)
            G.add_edges_from(arc.edges)
            r = (L+s)//2
            assert nx.radius(G) == r
            if L < A+4:
                assert (A,L,s) == (2,4,1)
                low = None
                for mask in range(1<<n):
                    H = G.copy()
                    H.add_edges_from((v,n+v) for v in range(n) if mask>>v&1)
                    lo = sum(w(H.degree[u]*H.degree[v]) for u,v in H.edges)-nx.radius(H)*Q
                    low = lo if low is None else min(low,lo)
                assert low > 0
                print("exception A=2,L=4: minimum gap lower numerator over",Q,":",low)
                continue
            assert r-(A+s)//2 >= 2
            # Return coordinate i represents rim vertex -i mod n;
            # coordinates 0 and L are the two arc endpoints.
            even = (L+s)%2 == 0
            centers = [0,1,L] if even else [1,L]
            used = set()
            for i in centers:
                d = nx.single_source_shortest_path_length(G,(-i)%n)
                assert max(d.values()) == r
                F = {v for v in G if d[v] == r}
                assert len(F) == (1 if even else 2)
                assert all(v>A and G.degree[v]==2 for v in F)
                assert not F & used
                used.update(F)
            tally["three forced degree-2 parents" if even else "two forced degree-2 parents"] += 1
print("one-arc structural checks",dict(tally),flush=True)

# Remaining target: multiple overlapping fan clusters spread around the
# entire rim. Translation by p is an automorphism, so p integer-distance
# rows suffice for the exact radius on a rim of order k*p.
def periodic(k,p,h,width,layout,step):
    n = k*p
    adj = [{(v-1)%n,(v+1)%n} for v in range(n)]
    for block,j in product(range(k),range(h)):
        offset = j if layout=="aligned" else j*p//h
        u = block*p+offset
        start = (-width//2 if layout=="aligned" else
                 -(width*((3*j+1)%(h+1))//(h+1)) if layout=="staggered" else
                 -width if j%2 else 0)
        for t in range(start+(j%step),start+width+1,step):
            v = (u+t)%n
            if v!=u:
                adj[u].add(v)
                adj[v].add(u)
    d = [len(N) for N in adj]
    oriented = Counter(d[u]*d[v] for u in range(p) for v in adj[u])
    assert all(c*k%2==0 for c in oriented.values())
    counts = {t:c*k//2 for t,c in oriented.items()}
    offsets = np.array([0]+d,dtype=np.int32).cumsum(dtype=np.int32)
    cols = np.fromiter((v for N in adj for v in N),dtype=np.int32,count=int(offsets[-1]))
    mat = csr_matrix((np.ones(len(cols),dtype=np.uint8),cols,offsets),shape=(n,n))
    D = shortest_path(mat,method="D",directed=True,unweighted=True,indices=np.arange(p))
    assert np.isfinite(D).all() and np.equal(D,np.floor(D)).all()
    r = int(D.max(axis=1).min())
    loss = n//2-r
    lo = sum(c*w(t) for t,c in counts.items())-r*Q
    hi = lo+sum(counts.values())
    return lo,hi,r,loss,counts

for p in (12,24,48,96,384):
    best = most = None
    tested = excluded = 0
    cases = product((3,4,7), sorted({1,2,4,isqrt(p)}),
                    (p//2,p-1,3*p//2),
                    ("aligned","staggered","alternating"),(1,2))
    if p == 384:
        cases = product((4,), (4,8,16), (p-1,), ("aligned","staggered","alternating"), (1,))
    for k,h,width,layout,step in cases:
        args = (k,p,h,width,layout,step)
        lo,hi,r,loss,counts = periodic(*args)
        if lo < 0:
            exact = sum(c/sp.sqrt(t) for t,c in counts.items())-r
            print("SIGN CHECK",args,r,counts,exact,sp.sign(exact),flush=True)
            if exact.is_negative:
                raise SystemExit
        tested += 1
        # Such a base excludes every leaf set: positive R increment,
        # whereas the radius can rise by at most one.
        excluded += lo >= Q
        if best is None or lo < best[0]:
            best = (lo,hi,args,r)
        num = loss*Q-hi
        if loss and (most is None or num*most[1] > most[0]*loss):
            most = (num,loss,args,r)
    print("period",p,"tested",tested,"arbitrary leaf sets excluded by base gap >=1",excluded,
          "minimum gap bracket numerators and witness",best,
          "largest certified Delta/loss lower numerator, loss, witness",most,
          "grid denominator",Q,flush=True)
```
