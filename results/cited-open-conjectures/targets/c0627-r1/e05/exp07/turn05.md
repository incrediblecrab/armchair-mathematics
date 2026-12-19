```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

def bits(x):
    return tuple((x >> j) & 1 for j in (2,1,0))

cube = np.array([bits(x) for x in range(8)], dtype=np.int16)
W = list(combinations(range(8),6))
U = [(a,)+tuple(x for x in w if x!=a) for w in W for a in w]
ui,wi = {u:i for i,u in enumerate(U)}, {w:i for i,w in enumerate(W)}
maps = []
for pi in permutations(range(3)):
    for flip in range(8):
        f = [sum(bits(x)[pi[j]] << (2-j) for j in range(3)) ^ flip for x in range(8)]
        maps.append(([ui[(f[u[0]],)+tuple(sorted(f[x] for x in u[1:]))] for u in U],
                     [wi[tuple(sorted(f[x] for x in w))] for w in W]))

def free(V):
    B = np.column_stack((np.ones(12,dtype=np.int16),V)).T.copy()%3
    r,piv = 0,[]
    for c in range(12):
        k = next((k for k in range(r,5) if B[k,c]),None)
        if k is None: continue
        B[[r,k]]=B[[k,r]]
        B[r]=B[r]*int(B[r,c])%3
        for k in range(r+1,5): B[k]=(B[k]-B[k,c]*B[r])%3
        piv.append(c)
        r+=1
    assert r==5
    return [c for c in range(12) if c not in piv]

def counts(sizes):
    a=np.indices(sizes,dtype=np.int16).reshape(6,-1).T
    return [a[a.sum(1)==t] for t in (18,27,36)]

L,R=counts((8,7,7,7,7,7)),counts((8,)*6)
weights=np.array([81,9,1],dtype=np.int16)
def bank(u,w):
    out=[]
    for l,r in zip(L,reversed(R)):
        lk=((-l@cube[list(u)])%9)@weights
        rk=((r@cube[list(w)])%9)@weights
        order=np.argsort(rk)
        lo,hi=np.searchsorted(rk[order],lk),np.searchsorted(rk[order],lk,side='right')
        a=np.repeat(np.arange(len(l)),hi-lo)
        b=np.arange(len(a))+np.repeat(lo-(np.cumsum(hi-lo)-(hi-lo)),hi-lo)
        out.append(np.column_stack((l[a],r[order[b]])))
    return np.vstack(out)

def table(idx,d):
    caps=[(5,2)]+[(3,3)]*len(idx)
    T=np.zeros((8,)+((7,)*len(idx)),dtype=np.int16)
    for x in np.ndindex(T.shape):
        s={0}
        for t,(M,m),delta in zip(x,caps,d):
            s={(v+j*delta)%9 for v in s for j in range(max(0,t-M),min(t,m)+1)}
        T[x]=sum(1<<v for v in s)
    return T

H=np.array(list(product(range(3),repeat=7)),dtype=np.int16).T
H0=np.array(list(product(range(3),repeat=2)),dtype=np.int16).T
H1=np.array(list(product(range(3),repeat=5)),dtype=np.int16).T
digits=np.array(list(product(range(3),repeat=6)),dtype=np.int16)
pow3=np.array([243,81,27,9,3,1],dtype=np.int16)
assert np.array_equal(digits@pow3,np.arange(729))
seen=set()
base=0
pending=Counter()
tests=Counter()
fails=Counter()
uniform=Counter()
example=None
examplesize=0
for i,u in enumerate(U):
    for j,w in enumerate(W):
        if (i,j) in seen: continue
        orb={(f[i],g[j]) for f,g in maps}
        seen.update(orb)
        mult=len(orb)
        V=np.column_stack((np.repeat([0,1],6),cube[list(u+w)])).astype(np.int16)
        J=free(V)
        jl=[c for c in J if c<6]
        jr=[c for c in J if c>=6]
        assert len(jl)==2 and len(jr)==5
        A=bank(u,w)
        assert np.all(A.sum(1)==54) and not np.any(A@V%9)
        Rcode=(A[:,6:]%3)@pow3
        B=A[np.all(A[:,6:]%3==0,axis=1)]
        Q=B[(B[:,0]<=3)&np.all(B[:,:6]%3==0,axis=1)]//3
        center=Q[:,J]@H%3
        # Each code is the entire six-component right multiplicity residue.
        # The remaining five free upper digits shift its height by 3 times this dot product.
        want=(-(digits[:,[c-6 for c in jr]]@H1))%3
        for mask in range(32):
            idx=[1+k for k in range(5) if mask>>k&1]
            ns=(Q[:,idx]==1).sum(1)
            if np.any(ns>=2): continue
            rem=np.flatnonzero(~np.any(np.where(ns[:,None]==0,center==0,center!=0),axis=0))
            base+=len(rem)*mult
            if not len(rem): continue
            assert len(idx)<=2
            cols=[0]+idx
            for d in product((1,2,4,5,7,8),*([(2,5,8)]*len(idx))):
                T=table(idx,d)
                small=T[tuple(B[:,c] for c in cols)]
                big=None
                for hh in rem:
                    h=np.zeros(12,dtype=np.int16)
                    h[J]=H[:,hh]
                    h[idx]=(h[idx]-1)%3
                    targets=(-(B@h)[:,None]-3*(B[:,jl]@H0))%9
                    for a in np.flatnonzero(~np.any((small[:,None]>>targets)&1,axis=0)):
                        pending[len(idx)]+=mult
                        hc=h.copy()
                        hc[jl]+=3*H0[:,a]
                        if big is None: big=T[tuple(A[:,c] for c in cols)]
                        target=(-A@hc)%9
                        states=np.zeros(len(A),dtype=np.uint8)
                        for t in range(3):
                            states |= (((big>>((target+3*t)%9))&1)<<t).astype(np.uint8)
                        reachable=np.zeros(729,dtype=np.uint8)
                        np.bitwise_or.at(reachable,Rcode,states)
                        # v=-1: all right fibers homogeneous, cap >=7.
                        # v>=0: retain just two identical packets at v; all other
                        # right fibers are homogeneous of cap >=7. Requiring
                        # x_v=0 mod 3 exactly enforces this packet restriction.
                        for v in range(-1,6):
                            tag=(len(idx),v>=0)
                            valid=(reachable!=0)
                            if v>=0: valid &= digits[:,v]==0
                            tests[tag]+=mult*243
                            if np.any(reachable[valid]==7):
                                uniform[tag]+=mult
                                continue
                            ok=np.any((reachable[valid,None]>>want[valid])&1,axis=0)
                            nfail=int((~ok).sum())
                            fails[tag]+=nfail*mult
                            if nfail and example is None:
                                hc1=hc.copy()
                                hc1[jr]+=3*H1[:,np.flatnonzero(~ok)[0]]
                                example=(u,w,idx,d,hc1.tolist(),v)
                                examplesize=len(A)
assert len(seen)==4704 and base==9168
assert pending=={0:12096,1:6480,2:10080}
print("Recovered all previously uncovered (5,2)-root normal forms:",sorted(pending.items()))
print("Right cap 7 on homogeneous vertices, six copies in identical packets at optional exceptional vertex.")
print("(unequal left fibers, exceptional right vertex): (tested, failed, geometry/low-label cases with one universally covering residue class)")
for k in sorted(tests): print(k,(tests[k],fails[k],uniform[k]))
print("First surviving truncated core: (left,right,unequal left indices,deltas,heights,right packet-only index), bank size:",example,examplesize)
```
