```python
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np

# Realize pairs of marks, rather than treating their joint character
# marginals as independent variables. The two indexed nines here have
# seven matched, affinely independent sites (one copy per mark).
def run(r):
    n = 3 + 2*r
    Q = 3**r
    powers = 3**np.arange(r, dtype=np.int32)
    G = ((np.arange(Q)[:, None] // powers) % 3).astype(np.int16)
    minus = ((-G % 3) @ powers).astype(np.int32)
    # sub[x,v] = v-x
    sub = np.empty((Q,Q), dtype=np.int16)
    for x in range(Q):
        sub[x] = ((G-G[x]) % 3) @ powers

    # H consists of seven barycentric coordinates summing to zero.
    # Store its first six. The seven sites e_i-1 sum to zero.
    U = [int(((np.eye(7,dtype=int)[i,:6]-1) % 3) @ powers[:6])
         for i in range(7)]
    def enc(a,z=0):
        return int(np.array(a[:6]) @ powers[:6]) + (729*z if r==7 else 0)

    reps = {}
    if r==6:
        # Simultaneous S7 on the frame; independent signs on a,b; swap marks.
        for c in combinations_with_replacement(range(9),7):
            a = tuple(x//3 for x in c); b = tuple(x%3 for x in c)
            if sum(a)%3 or sum(b)%3: continue
            key = min(tuple(sorted(3*(s*x%3)+(t*y%3) for x,y in zip(v,w)))
                      for v,w in [(a,b),(b,a)] for s in (1,-1) for t in (1,-1))
            if key not in reps:
                reps[key]=(enc(a),enc(b))
    else:
        # For a pair spanning rank 7, one completion is outside H.
        # A shear fixing H makes a=e7, and b has last coordinate 0 or 1.
        for b in combinations_with_replacement(range(3),7):
            if sum(b)%3: continue
            for z in (0,1):
                key=(z,min(b,tuple(sorted(-x%3 for x in b))))
                if key not in reps:
                    reps[key]=(729,enc(b,z))

    def layers(seq,lim):
        D=np.zeros((lim+1,Q),dtype=np.int64); D[0,0]=1
        for i,x in enumerate(seq):
            k=min(i+1,lim)
            D[1:k+1] += D[:k][:,sub[x]]
        return D

    stats=Counter()
    records=[]
    for key,(a,b) in sorted(reps.items()):
        M=U+[a,int(minus[a])]+U+[b,int(minus[b])]
        D=layers(M,18)
        assert D[18,0]==1
        if D[3,0]:
            stats["marked union already has triple"]+=1
            continue
        # The marked union sums to zero. A choice of h outsiders must
        # avoid every (h-3)-term deletion sum from the marked union.
        holes=[np.ones(Q,dtype=bool) if h<3 else D[h-3]==0 for h in range(n+1)]
        sizes=[int(x.sum()) for x in holes]
        hs=[h for h in range(3,n+1) if sizes[h]==0]
        if hs:
            stats["full deletion layer"]+=1
            continue
        possible=holes[n].copy()
        # If tau is the sum of all outsiders, every h-subset and its
        # complement have sums adding to tau.
        for h in range(1,n//2+1):
            if sizes[h]+sizes[n-h]>Q: continue
            ii,jj=(h,n-h) if sizes[h]<=sizes[n-h] else (n-h,h)
            mask=np.zeros(Q,bool)
            for x in np.flatnonzero(holes[ii]):
                mask |= holes[jj][sub[x]]
                if np.all(mask[possible]): break
            possible &= mask
            if not possible.any(): break
        if not possible.any():
            stats["incompatible complementary tail layers"]+=1
            continue
        stats["survives layer tests"]+=1
        records.append((min(sizes[3:]),sum(sizes[3:]),a,b,
                        int(possible.sum()),sizes[3:]))
    print("rank",r,"canonical frame-pair models",len(reps),
          "exact classification",dict(stats),flush=True)
    records.sort(reverse=True)
    print("hardest residuals (min holes,total holes,a,b,possible tau,holes h=3..n)",
          records[:4],flush=True)

    # Realize tails for the surviving pairs with the largest smallest
    # hole layer. All descent scores are unrestricted indexed counts.
    rng=np.random.default_rng(20261204+r)
    for _,__,a,b,___,____ in records[:4]:
        M=U+[a,int(minus[a])]+U+[b,int(minus[b])]
        best=None
        for attempt in range(4):
            seq=M.copy()
            D=layers(seq,21)
            for j in range(n):
                allowed=np.flatnonzero(D[2,minus]==0)
                if not len(allowed): break
                score=D[min(20,len(seq)-3),minus[allowed]]
                candidates=allowed[score==score.min()]
                x=int(rng.choice(candidates))
                seq.append(x)
                D[1:] += D[:-1][:,sub[x]]
            if len(seq)!=18+n: continue
            for sweep in range(12):
                before=int(D[21,0])
                for j0 in rng.permutation(n):
                    j=18+int(j0); old=seq[j]
                    # Divide the indexed product by the old linear factor.
                    for k in range(1,22):
                        D[k]-=D[k-1,sub[old]]
                    allowed=np.flatnonzero(D[2,minus]==0)
                    costs=D[20,minus[allowed]]
                    win=allowed[costs==costs.min()]
                    x=int(rng.choice(win))
                    seq[j]=x
                    D[1:]+=D[:-1][:,sub[x]]
                if int(D[21,0])==before: break
            fresh=layers(seq,21)
            assert np.array_equal(fresh,D) and D[3,0]==0
            value=int(D[21,0])
            if best is None or value<best[0]: best=(value,seq[18:].copy())
        print("realized pair",a,b,"best exact (N21,tail)",best,flush=True)
        if best is not None and best[0]==0:
            print("COUNTEREXAMPLE base-three little-endian terms",M+best[1],flush=True)
            return

for rank in (6,7):
    run(rank)
```
