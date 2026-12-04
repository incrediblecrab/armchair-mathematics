```python
from pathlib import Path
from itertools import permutations, combinations
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# Refine M11 x S5 to J=M11 x S4, fixing label 15. The index
# [J:K]=3456 is a 5-adic unit, unlike the previous projection.
# Count K-columns inside J blocks; do not require a union of J blocks.
def perm(cycles):
    p=list(range(11))
    for c in cycles:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1]=j-1
    return tuple(p)

gens=[perm([list(range(1,12))]),perm([[3,7,11,8],[4,10,5,6]])]
W=[tuple(range(11))]
seen=set(W)
for w in W:
    for s in gens:
        v=tuple(s[i] for i in w)
        if v not in seen:
            W.append(v); seen.add(v)
norm={tuple(w.index(i) for i in range(4)):w for w in W}
assert len(norm)==len(W)==7920
assert all(tuple((a*x+b)%11 for x in range(11)) in seen
           for a in (1,3,4,5,9) for b in range(11))
H=np.empty((322560,16),np.uint8)
z=0
for a,b,c,d in permutations(range(1,16),4):
    if c==a^b or d in (a^b,a^c,b^c,a^b^c): continue
    L=[0]
    for v in (a,b,c,d): L += [x^v for x in L]
    H[z:z+16]=np.arange(16,dtype=np.uint8)[:,None]^np.array(L,np.uint8)
    z+=16
assert z==len(H)

P=[(0,1,2,3)+p for p in permutations(range(4,11))]
ix={p:i for i,p in enumerate(P)}
transport, ids, reps, sizes={},[],[],[]
for j,S in enumerate(((0,1,2,4,8),(0,1,2,3,4))):
    C=tuple(i for i in range(16) if i not in S)
    mask=(1<<H[:,S].astype(np.int32)).sum(axis=1)
    masks,first=np.unique(mask,return_index=True)
    for m,f in zip(masks,first):
        assert int(m) not in transport
        transport[int(m)]=j,tuple(map(int,H[f,list(C)])),tuple(map(int,H[f,list(S)]))
    acts=[]
    for h in H[mask==sum(1<<i for i in S)]:
        ac=tuple(C.index(int(h[i])) for i in C)
        am=tuple(S.index(int(h[i])) for i in S)
        acts.append((ac,tuple(am.index(i) for i in range(5))))
    ID=[-1]*(5*len(P))
    for start,p in enumerate(P):
        for mark in range(5):
            if ID[5*start+mark]>=0: continue
            orbit=set()
            for ac,am in acts:
                v=tuple(p[i] for i in ac)
                w=norm[v[:4]]
                orbit.add(5*ix[tuple(w[x] for x in v)]+am[mark])
            for u in orbit:
                assert ID[u]==-1
                ID[u]=len(reps)
            inv=[None]*16
            for i,v in zip(C,p): inv[i]=v
            for i,v in zip((i for i in S if i!=S[mark]),range(11,15)): inv[i]=v
            inv[S[mark]]=15
            reps.append(inv)
            qj,rem=divmod(len(orbit)*len(masks)*7920*24,2*55*len(H))
            assert not rem and qj>0 and qj%5
            sizes.append(qj)
    ids.append(ID)
assert len(transport)==4368 and sum(sizes)==589680
def identify(g):
    j,C,S=transport[sum(1<<i for i,v in enumerate(g) if v>=11)]
    v=tuple(g[i] for i in C)
    w=norm[v[:4]]
    return ids[j][5*ix[tuple(w[x] for x in v)]+S.index(g.index(15))]
n=len(reps)
A=np.zeros((n,n),dtype=np.int64)
for j,g in enumerate(reps):
    assert identify(g)==j
    for u,v in combinations(range(16),2):
        h=g.copy()
        h[u],h[v]=h[v],h[u]
        A[identify(h),j]+=1
q=np.array(sizes,dtype=np.int64)
assert (A.sum(axis=0)==120).all() and np.array_equal(A@q,120*q)
assert np.array_equal(A*q,(A*q).T)
np.savez_compressed("square55_m11_s4.npz",A=A,q=q,reps=np.array(reps))
print("M11 x S4 blocks:",n,"sizes:",sorted(Counter(sizes).items()),flush=True)

# Pivot at units; if no unit remains, divide the entire residual system
# by p. Track original row operations to certify any inconsistent RHS.
def padic(A,q,p,k):
    n=len(q); m=p**k
    B=A.copy()%m; b=q.copy()%m; U=np.eye(n,dtype=np.int64)
    r=0; d=1; ranks=[]
    while r<n and d<m:
        mod=m//d
        nz=np.flatnonzero(B[r:,r:]%p)
        if not len(nz):
            ranks.append(r)
            bad=np.flatnonzero(b[r:]%p)
            if len(bad):
                i=r+int(bad[0]); divisor=d*p
                w=U[i]%divisor
                assert not (w@A%divisor).any() and int(w@q)%divisor
                return ranks,(divisor,int(w@q)%divisor,
                              [(i,int(wi)) for i,wi in enumerate(w) if wi])
            B[r:,r:]//=p; b[r:]//=p; d*=p
            continue
        i,j=divmod(int(nz[0]),n-r); i+=r; j+=r
        B[[r,i]]=B[[i,r]]; b[[r,i]]=b[[i,r]]; U[[r,i]]=U[[i,r]]
        B[:,[r,j]]=B[:,[j,r]]
        mult=pow(int(B[r,r]),-1,mod)
        fr=B[r+1:,r].copy()*mult%mod
        B[r+1:,r:]=(B[r+1:,r:]-fr[:,None]*B[r,r:])%mod
        b[r+1:]=(b[r+1:]-fr*b[r])%mod
        U[r+1:]=(U[r+1:]-fr[:,None]*U[r])%m
        r+=1
    return ranks+[r],None

tasks=[("M11xS4",A,q)]
path=Path("square55_matching_8.npz")
if path.exists():
    with np.load(path) as old:
        tasks.append(("8-edge matching",old["A"],old["q"]))
for name,M,b in tasks:
    print(name,flush=True)
    cert=None
    for p,k in ((5,5),(2,8),(3,5)):
        ranks,cert=padic(M,b,p,k)
        print("prime",p,"cumulative pivots",ranks,"dual",cert,flush=True)
        if cert: break
    if cert: break
    ub=np.min(np.where(M>0,b[:,None]//np.maximum(M,1),10**9),axis=0)
    res=milp(np.zeros(len(b)),integrality=np.ones(len(b)),
             bounds=Bounds(np.zeros(len(b)),np.minimum(ub,b)),
             constraints=LinearConstraint(M,b,b),options={"time_limit":45})
    print("bounded integer projection:",res.message,flush=True)
    if res.x is not None:
        y=np.rint(res.x).astype(np.int64)
        print("exact witness checks:",np.array_equal(M@y,b),
              bool(((0<=y)&(y<=b)).all()),"sum",int(y.sum()),flush=True)
        np.save("square55_counts_"+str(len(b))+".npy",y)
```
