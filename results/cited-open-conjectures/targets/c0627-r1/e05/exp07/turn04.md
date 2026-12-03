```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

def bits(x):
    return tuple((x >> j) & 1 for j in (2,1,0))

cube = np.array([bits(x) for x in range(8)], dtype=np.int16)
W = list(combinations(range(8),6))
U = [(a,)+tuple(x for x in w if x!=a) for w in W for a in w]
ui, wi = {s:i for i,s in enumerate(U)}, {s:j for j,s in enumerate(W)}
maps = []
for pi in permutations(range(3)):
    for flip in range(8):
        f = [sum(bits(x)[pi[j]] << (2-j) for j in range(3)) ^ flip for x in range(8)]
        maps.append(([ui[(f[u[0]],)+tuple(sorted(f[x] for x in u[1:]))] for u in U],
                     [wi[tuple(sorted(f[x] for x in w))] for w in W]))

# Full positive-split family, in fact any splits with >=2 split slice-1 fibers:
# request 3 at the cap-7 vertex of slice 0, and 3 or 6 everywhere else.
Y = []
for c in combinations(range(1,12),6):
    y = np.full(12,3,dtype=np.int16)
    y[list(c)] = 6
    if y[6:].sum()%9==0:
        Y.append(y)
Y = np.array(Y)
hist = Counter()
for u in U:
    for w in W:
        n = int(np.all(Y @ cube[list(u+w)] % 9 == 0,axis=1).sum())
        hist[n] += 1
assert min(hist)>0
for m in (7,8):
    for a in range(m+1):
        for x in ([3] if m==7 else [3,6]):
            assert any(i%3==0 for i in range(max(0,x-(m-a)),min(x,a)+1))
        if 0<a<m:
            for x in (3,6):
                assert min(x,a)-max(0,x-(m-a))>=1
assert all({(i*d+j*e)%9 for i,j in product(range(2),repeat=2)}=={0,3,6}
           for d,e in product((3,6),repeat=2))
print("root fixed at 3: interior projected profiles -> labeled geometries:",sorted(hist.items()))
print("All allocations with >=2 split slice-1 fibers covered: homogeneous triples in slice 0,"
      " then two independent order-three switches in slice 1.")

# Stronger test, including degenerate allocations: discard all but two identical
# packets per slice-1 fiber. Test the modulo-3 packet survivors by exact mod-9
# supports, allowing non-tripled selections in slice 0. No slice-1 split needed.
H = np.array(list(product(range(3), repeat=7)),dtype=np.int16).T
upper = np.array(list(product(range(3), repeat=2)),dtype=np.int16).T
P = np.array(list(product(range(3),repeat=6)),dtype=np.int16)
L = np.indices((8,7,7,7,7,7),dtype=np.int16).reshape(6,-1).T
L = L[np.isin(L.sum(1),[18,27,36])]
def free(V):
    B = np.column_stack((np.ones(12,dtype=np.int16),V)).T.copy()%3
    r,piv = 0,[]
    for c in range(12):
        k = next((k for k in range(r,5) if B[k,c]),None)
        if k is None: continue
        B[[r,k]]=B[[k,r]]
        B[r]=B[r]*int(B[r,c])%3
        for k in range(r+1,5): B[k]=(B[k]-B[k,c]*B[r])%3
        r+=1
        piv.append(c)
    assert r==5 and sum(c<6 for c in piv)==4
    return [c for c in range(12) if c not in piv]

def key(n,v):
    return n*729+int(v[0])*81+int(v[1])*9+int(v[2])

def projected(u,w):
    # All selected slice-1 counts are three times the numbers of packets.
    rq=3*(P @ cube[list(w)])%9
    bucket={}
    for j,(n,v) in enumerate(zip(3*P.sum(1),rq)):
        bucket.setdefault(key(int(n),v),[]).append(j)
    lv=L @ cube[list(u)]%9
    ix=np.flatnonzero(np.all(lv%3==0,axis=1))
    pairs=[(i,j) for i in ix for j in bucket.get(key(54-int(L[i].sum()),-lv[i]%9),())]
    a,b=np.array(pairs,dtype=int).T
    return np.column_stack((L[a],3*P[b]))

def options(S,d,lo,hi):
    T=np.zeros_like(S)
    for k in range(int(lo.min()),int(hi.max())+1):
        z=k*d%9
        T |= np.where(((lo<=k)&(k<=hi))[:,None], ((S<<z)|(S>>(9-z)))&511,0)
    return T

seen=set()
basefails=Counter()
tests=Counter()
miss=Counter()
example=None
for i,u in enumerate(U):
    for j,w in enumerate(W):
        if (i,j) in seen: continue
        orbit={(f[i],g[j]) for f,g in maps}
        seen.update(orbit)
        V=np.column_stack((np.repeat([0,1],6),cube[list(u+w)]))
        J=free(V)
        X=projected(u,w)
        Q=X[(X[:,0]<=3)&np.all(X[:,:6]%3==0,axis=1)]//3
        center=Q[:,J]@H%3
        for mask in range(32):
            idx=[1+k for k in range(5) if mask>>k&1]
            ns=(Q[:,idx]==1).sum(1)
            if np.any(ns>=2): continue
            rem=np.flatnonzero(~np.any(np.where(ns[:,None]==0,center==0,center!=0),axis=0))
            if not len(rem): continue
            basefails[len(idx)]+=len(rem)*len(orbit)
            # Unequal packet heights at masked vertices: orient baseline residue
            # as center-1. Retain three copies at each height. Unmasked: six
            # homogeneous copies. At cap seven use one of three dominated cores.
            for major,minor in ((6,0),(5,2),(4,3)):
                A=X[X[:,0]<=major+minor]
                deltas=np.array(list(product((1,2,4,5,7,8) if minor else (0,),
                                              *([(2,5,8)]*len(idx)))),dtype=np.int16)
                S=np.ones((len(A),len(deltas)),dtype=np.int32)
                for col,v,M,m in [(0,0,major,minor)]+[(k+1,v,3,3) for k,v in enumerate(idx)]:
                    S=options(S,deltas[:,col],np.maximum(0,A[:,v]-M),np.minimum(m,A[:,v]))
                for hh in rem:
                    h=np.zeros(12,dtype=np.int16)
                    h[J]=H[:,hh]
                    h[idx]=(h[idx]-1)%3
                    targets=(-(A@h)[:,None]-3*(A[:,[c for c in J if c<6]]@upper))%9
                    ok=np.any((S[:,None,:]>>targets[:,:,None])&1,axis=0)
                    tag=(len(idx),major,minor)
                    tests[tag]+=ok.size*len(orbit)
                    failures=int((~ok).sum())
                    miss[tag]+=failures*len(orbit)
                    if failures and example is None:
                        a,b=np.argwhere(~ok)[0]
                        hc=h.copy()
                        hc[[c for c in J if c<6]]+=3*upper[:,a]
                        example=(u,w,idx,(major,minor),hc.tolist(),deltas[b].tolist())
assert sum(basefails.values())==9168
print("packet-survivor checks, weighted by labeled geometry orbit;"
      " (#unequal, root major, root minor): (normalized tests, uncovered)")
for tag in sorted(tests): print(tag,(tests[tag],miss[tag]))
print("first uncovered truncated core (vertices,mask indices,root caps,base heights,deltas):",example)
```
