```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Every rank-three residual six-set has an affine basis. Enumerate sets up
# to affine equivalence, then try every assignment of the six capacities.
V = np.array(list(product(range(5), repeat=3)), dtype=np.int16)
w = np.array([25,5,1], dtype=np.int16)
def ids(x): return (x % 5) @ w
base = (0,25,5,1)
others = sorted(set(range(125))-set(base))
unseen = set(combinations(others,2))
orders = np.array(list(permutations(range(6))), dtype=int)
invs = np.array([0,1,3,2,4],dtype=np.int16)
reps = []
while unseen:
    pair = min(unseen)
    A = V[list(base+pair)]
    B = A[orders] - A[orders[:,0],None]
    a,b,c = (B[:,i] for i in [1,2,3])
    adj = np.stack([np.cross(b,c),np.cross(c,a),np.cross(a,b)],axis=2)
    det = (a*adj[:,:,0]).sum(axis=1)%5
    ok = det!=0
    rest = ids(((B[ok,4:,:] @ adj[ok]) % 5)*invs[det[ok],None,None])
    orb = {tuple(p) for p in np.sort(rest,axis=1).tolist()}
    assert pair in orb and orb <= unseen
    unseen -= orb
    reps.append((base+pair,len(orb)))
print("Rank-three six-set support orbits:",len(reps),
      "normalized representatives accounted for:",sum(n for _,n in reps),flush=True)

lines = np.array(sorted({tuple(sorted(ids(V[i]+np.arange(5)[:,None]*(V[j]-V[i])).tolist()))
                         for i,j in combinations(range(125),2)}))
# Plane holes are exact scalar/plane failures, not an assertion about N30.
profiles = [p for p in combinations_with_replacement(range(1,5),6) if sum(p)==18]
def cv(n):
    return np.array([u for u in product(range(5),repeat=6) if sum(u)==n],dtype=np.int16)
C5,C10=cv(5),cv(10)
for p in profiles:
    caps = np.array(sorted(set(permutations(p))),dtype=np.int16)
    ok5 = (C5[None,:,:]<=caps[:,None,:]).all(axis=2)
    ok10 = (C10[None,:,:]<=caps[:,None,:]).all(axis=2)
    H, L = Counter(), Counter()
    examples=[]
    for A,_ in reps:
        U=V[list(A)]
        S5=ids(C5@U)
        S10=ids(C10@U)
        for k in np.flatnonzero(~ok5[:,S5==0].any(axis=1)):
            hit=np.zeros(125,dtype=bool)
            hit[S10[ok10[k]]]=True
            nh=125-int(hit.sum())
            H[nh]+=1
            nl=0 if nh<5 else int((~hit[lines].any(axis=1)).sum())
            L[nl]+=1
            if nl and len(examples)<2:
                examples.append((A,caps[k].tolist(),nh,nl,
                                 lines[~hit[lines].any(axis=1)][0].tolist()))
    print("capacity",p,"N5-free (support orbit, labeled capacity) cases",sum(H.values()),
          "missed-point histogram",sorted(H.items()),"missed-line histogram",sorted(L.items()),
          "examples (sites encoded 25x+5y+z, caps, #holes, #lines, first missed line)",
          examples,flush=True)
```
