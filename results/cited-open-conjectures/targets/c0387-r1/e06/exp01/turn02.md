```python
from itertools import combinations_with_replacement, product
from math import comb
from collections import Counter
import numpy as np

# A has three labelled vertices, with x_0=0. Each B vertex has type
# (I,O): its incoming arcs come from I, and its outgoing arcs go to O.
types = [(I,O) for I in range(1,8) for O in range(1,8)
         if (I|O).bit_count() >= 2]
T = len(types)
full = np.array([I|O == 7 for I,O in types], dtype=int)
cuts = np.array([sum(1 << j for j,S in enumerate(range(1,7))
                     if I&S and O&(7^S)) for I,O in types], dtype=int)

def tuples(m):
    return np.array(list(combinations_with_replacement(range(T),m)), dtype=int)

def factors(k):
    # Every simple path on the three A vertices uses at most two
    # A->B->A transitions. Strong connectivity therefore gives this box.
    X = np.array([(0,a,b) for a,b in product(range(-2*k,2*k+1),repeat=2)])
    return np.array([
        np.maximum(0, 1+k+X[:,[j for j in range(3) if I>>j&1]].min(axis=1)
                         -X[:,[j for j in range(3) if O>>j&1]].max(axis=1))
        for I,O in types], dtype=np.int64)

F = {k:factors(k) for k in range(1,4)}
left = tuples(2)
FL = {k:M[left[:,0]]*M[left[:,1]] for k,M in F.items()}

def real_gamma(g):
    a = list(g)
    while a and a[-1]==0:
        a.pop()
    if len(a)<=2:
        return True
    if len(a)==3:
        c,b,a = a
        return b*b >= 4*a*c
    d,c,b,a = a
    return 18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d >= 0

def brute(ids,k):
    # Re-enumerate the responsible counts, without interval products:
    # propagate arc bounds and branch on one individual coordinate at a time.
    b = len(ids)
    n = 3+b
    arcs = []
    for j,t in enumerate(ids,3):
        I,O = types[t]
        arcs.extend((v,j,0) for v in range(3) if I>>v&1)
        arcs.extend((j,v,k) for v in range(3) if O>>v&1)
    def visit(lo,hi):
        while True:
            changed = False
            for u,v,w in arcs:
                if hi[u]+w < hi[v]:
                    hi[v] = hi[u]+w
                    changed = True
                if lo[v]-w > lo[u]:
                    lo[u] = lo[v]-w
                    changed = True
                if lo[u]>hi[u] or lo[v]>hi[v]:
                    return 0
            if not changed:
                break
        free = [j for j in range(n) if lo[j]<hi[j]]
        if not free:
            return 1
        j = min(free,key=lambda j:hi[j]-lo[j])
        ans = 0
        for z in range(lo[j],hi[j]+1):
            l,h = lo[:],hi[:]
            l[j]=h[j]=z
            ans += visit(l,h)
        return ans
    return visit([0]+[-n*k]*(n-1),[0]+[n*k]*(n-1))

for b in (3,4,5):
    n,s = b+3,b+1
    K = s//2
    right = tuples(b-2)
    fr = full[right].sum(axis=1)
    cr = np.bitwise_or.reduce(cuts[right],axis=1)
    FR = {k:M[right].prod(axis=1) for k,M in F.items() if k<=K}
    hist = Counter()
    witnesses = {}
    for li,(a,c) in enumerate(left):
        # If >=3 B vertices touch all of A there is a K_3,3.
        # Otherwise draw the A triangle, put the <=2 triple-neighbors
        # on opposite sides, and route each double-neighbor along its edge.
        # With >=3 triple-neighbors all remaining double-neighbors preserve
        # biconnectivity. The six directed cuts test strong connectivity.
        ok = np.flatnonzero((right[:,0]>=c) & (fr+full[a]+full[c]>=3)
                            & ((cr|cuts[a]|cuts[c])==63))
        if not len(ok):
            continue
        L = [np.ones(len(ok),dtype=np.int64)]
        for k in range(1,K+1):
            assert (4*k+1)**2*(5*k+1)**b < 2**63
            L.append(FR[k][ok] @ FL[k][li])
        gs = []
        for i in range(K+1):
            h = sum((-1)**j*comb(n,j)*L[i-j] for j in range(i+1))
            gs.append(h-sum(comb(s-2*j,i-j)*z for j,z in enumerate(gs)))
        for j,g in enumerate(zip(*(row.tolist() for row in gs))):
            hist[g] += 1
            if min(g)<0:
                ids = (a,c,*right[ok[j]].tolist())
                counts = [int(x[j]) for x in L]
                print("NEGATIVE",b,[types[i] for i in ids],counts,g,
                      "independent",[brute(ids,k) for k in range(K+1)],flush=True)
                raise SystemExit
            if 0 in g and 'zero' not in witnesses:
                witnesses['zero'] = ([types[i] for i in (a,c,*right[ok[j]])],
                                      [int(x[j]) for x in L],g)
    print("shape",(3,b),"exhaustive_B_permutation_classes",sum(hist.values()),
          "distinct_profiles",len(hist),"coordinate_minima",tuple(map(min,zip(*hist))),
          "coordinate_maxima",tuple(map(max,zip(*hist))),
          "zero_entries",sum(g.count(0)*q for g,q in hist.items()),
          "nonreal_cases",sum(q for g,q in hist.items() if not real_gamma(g)),
          "witnesses",witnesses,flush=True)
```
