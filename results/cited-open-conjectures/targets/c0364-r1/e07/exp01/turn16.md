```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
import hashlib, time
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()
# At the double-leading-flat top Weyl facet, subtract ONE marked elementary
# rank-seven hive. Bound the number of hives in the remainder, rather than
# merely using its nonemptiness. All computations are uniform in gap size.
def grid(n):
    V=[(i,j) for j in range(n+1) for i in range(n+1-j)]
    ix={p:k for k,p in enumerate(V)}
    e=defaultdict(list)
    def tri(a,b,c):
        for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
            e[tuple(sorted((ix[p],ix[q])))].append(ix[t])
    for i,j in V:
        if i+j<n: tri((i,j),(i+1,j),(i,j+1))
        if i+j<n-1: tri((i+1,j),(i,j+1),(i+1,j+1))
    rh=[(*a,*b) for a,b in sorted(e.items()) if len(b)==2]
    R=np.zeros((len(rh),len(V)),dtype=np.int16)
    for k,(a,b,c,d) in enumerate(rh): R[k,[a,b,c,d]]=[1,1,-1,-1]
    paths=[[ix[i,0] for i in range(n+1)],[ix[n-i,i] for i in range(n+1)],
           [ix[0,i] for i in range(n+1)]]
    D=np.zeros((3,n,len(V)),dtype=np.int16)
    for s,path in enumerate(paths):
        for i,(p,q) in enumerate(zip(path,path[1:])): D[s,i,[p,q]]=[-1,1]
    return V,ix,R,D
@lru_cache(None)
def lr2(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; used=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; tab[i,j]=v
            total+=go(t+1)
            used[v]-=1; del tab[i,j]
            if total>=2: return 2
        return total
    return go(0)
def facets(n):
    out=[]
    for r in range(1,n):
        ps={sum(1<<p for p in s):tuple(reversed([p-i for i,p in enumerate(s)]))
            for s in combinations(range(n),r)}
        groups=defaultdict(list)
        for k,a in ps.items(): groups[sum(a)].append(k)
        for i,a in ps.items():
            for j,b in ps.items():
                if i>j: continue
                for k in groups[sum(a)+sum(b)]:
                    if lr2(a,b,ps[k])==1:
                        out.append((i,j,k))
                        if i!=j: out.append((j,i,k))
    return sorted(out)
def mask(a): return sum(1<<int(i) for i in np.flatnonzero(a))
def ibits(m):
    while m:
        u=m&-m; yield u.bit_length()-1; m-=u
V,ix,R,D=grid(7)
F=facets(7); E=facets(8); ei={f:i for i,f in enumerate(E)}
lift=np.array([ei[tuple(1+2*x for x in f)] for f in F])
rk=np.array([a.bit_count() for a,b,c in E])
mar=np.where((rk>=2)&(rk<=6),2,1)
H=np.array([sum((1 if s<2 else -1)*D[s,list(ibits(m))].sum(axis=0)
                for s,m in enumerate(f)) for f in F],dtype=np.int16)
G=(D[:,:-1]-D[:,1:]).reshape(18,36)
# A zero gap or zero Horn slack forces precisely the listed rhombi to
# vanish as an equation; no claim that these are all implied flats.
flat=[]
obj=np.random.default_rng(413).random(63)
for a in np.vstack((G,H)):
    v=linprog(obj,A_eq=R.T,b_eq=a,bounds=(0,1),method="highs").x
    S=np.flatnonzero(v>.5)
    assert np.array_equal(R[S].sum(axis=0),a)
    flat.append(sum(1<<int(i) for i in S))
x,y=np.array(V).T
hp=set()
for k in range(8):
    for v in (x,y,x+y): hp.add(tuple(np.minimum(0,v-k)))
for a,b in V:
    for s in (-1,1): hp.add(tuple(np.minimum(np.minimum(0,s*(x-a)),s*(b-y))))
el=[]
for h in sorted(hp):
    h=np.array(h,dtype=np.int16); z=R@h
    assert min(z)>=0
    if not any(z): continue
    a=D@h
    gg=(a[:,:-1]-a[:,1:]).ravel()
    assert np.all((gg==0)|(gg==1))
    marks=[int(a[1,0]-h[ix[q-1,1]]+h[ix[q,0]]) for q in range(1,8)]
    assert min(marks)>=0
    el.append((mask(z),gg,H@h,marks,h))

cost=[sum(not(m&((1<<j)-(1<<i))) for i,j in combinations(range(8),2)) for m in range(128)]
cases=np.array([(l,m,n) for l in range(0,128,2) if cost[l]<=9
                for m in range(0,128,2) if cost[m]<=9 and cost[l]+cost[m]<=13
                for n in range(128) if cost[n]<=9 and cost[l]+cost[m]+cost[n]<=13],dtype=np.int32)
N=len(cases); nb=(N+7)//8; allm=(1<<N)-1
def pack(v): return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def unpack(w):
    return np.unpackbits(np.frombuffer(w.to_bytes(nb,"little"),dtype=np.uint8),bitorder="little")[:N].view(bool)
masks=cases[:,0]|(cases[:,1]<<7)|(cases[:,2]<<14)
P=[pack((masks>>i)&1) for i in range(21)]
swapindex={tuple(v):i for i,v in enumerate(cases.tolist())}
swap=np.array([swapindex[m,l,n] for l,m,n in cases.tolist()])
@lru_cache(None)
def clear(g):
    if not g: return allm
    v=g&-g
    return clear(g^v)&~P[v.bit_length()-1]
@lru_cache(None)
def atleast(g,k):
    if k<=0: return allm
    if g.bit_count()<k: return 0
    v=g&-g
    return (P[v.bit_length()-1]&atleast(g^v,k-1))|atleast(g^v,k)
forms=np.array([[(-1 if s<2 else 1)*(m>>i).bit_count()
                 for s,m in enumerate(f) for i in range(1,8)] for f in E],dtype=np.int8)
@lru_cache(None)
def improve(j,d):
    if d<=0: return allm
    diff=forms[j]-forms
    const=mar+rk[j]-rk-mar[j]
    diff[:,[0,7]]=0
    ids=np.flatnonzero((np.count_nonzero(diff,axis=1)<=5)&
                       (np.maximum(diff,0).sum(axis=1)+const>=d))
    gains=set()
    for i in ids:
        v=diff[i]; k=int(d-const[i])
        if k<=0: gains.add((mask(v<0),0,0)); continue
        pos=mask(v>0)
        if pos.bit_count()>=k: gains.add((mask(v<0),pos,k))
    w=0
    for neg,pos,k in sorted(gains,key=lambda a:(a[0].bit_count(),a[2])):
        w |= clear(neg)&atleast(pos,k)
        if w==allm: break
    return w

inner=[ix[p] for p in V if min(*p,7-sum(p))>0]
X=((np.arange(1<<15)[:,None]>>np.arange(15))&1).astype(np.int16)
Z=X@R[:,inner].T
invisible=[int.from_bytes(np.packbits(Z[:,i]==0,bitorder="little").tobytes(),"little")
           for i in range(63)]
allvec=((1<<(1<<15))-1)^1
allrows=(1<<63)-1
@lru_cache(None)
def dimension(W):
    U=0
    for z,_,_,_,_ in el:
        if W&z==0: U|=z
    v=allvec
    for i in ibits(U^allrows):
        v &= invisible[i]
        if not v: return 0
    # A two-dimensional real linear subspace has at most four binary
    # vectors INCLUDING zero: restrict to two independent coordinates.
    k=v.bit_count()
    if k>3: return 3
    if k==3:
        a,b,c=list(ibits(v))
        if a^b!=c: return 3  # independent over F2, hence also over Q
    return min(k,2)

levels=np.zeros((7,N),dtype=np.uint8)
pending=[]; digest=hashlib.sha256(); stats=Counter()
base=mar[lift]-1
for q in range(2,7):
    gm=[]
    for j in range(18):
        t,i=divmod(j,6)
        g=P[7*t+i+1]
        delta=int(t==0 and i==q-1)-int(t==0 and i==q-2)
        gm.append([allm if k<=delta else g if k==delta+1 else 0 for k in (0,1,2)])
    membership=np.array([(i>>(q-1))&1 for i,j,k in F])
    for u,(sl,gg,sal,marks,h) in enumerate(el):
        if not marks[q-1]: continue
        w=P[q-1]
        for j,g in enumerate(gg): w &= gm[j][int(g)]
        if not w: continue
        deficits=sal-base-membership
        for j in sorted(np.flatnonzero(deficits>0),key=lambda j:-int(deficits[j])):
            w &= improve(int(lift[j]),int(deficits[j]))
            if not w: break
        if not w: continue
        # A family of sufficient lower bounds only. If a residual facet
        # cannot be certified positive, impose its zero identity on the
        # AUXILIARY family, not on the target itself.
        bad={}
        def flag(p,S):
            if p: bad[p]=bad.get(p,0)|S
        for j,g in enumerate(gg):
            flag(w&~gm[j][int(g)+1],flat[j])
        for j in np.flatnonzero(deficits>=0):
            pos=improve(int(lift[j]),int(deficits[j])+1)
            flag(w&~pos,flat[18+j])
        W=np.zeros(N,dtype=np.uint64)
        for p,S in bad.items(): W[unpack(p)] |= np.uint64(S)
        sel=np.flatnonzero(unpack(w))
        ws,inv=np.unique(W[sel],return_inverse=True)
        dd=np.array([dimension(int(s)) for s in ws],dtype=np.uint8)
        levels[q-1,sel]=np.maximum(levels[q-1,sel],1+dd[inv])
        pending.append((q,u,sel,W[sel].copy()))
        stats["nonempty marked-seed charts"]+=1
        digest.update(bytes((q,u))+ws.tobytes()+dd.tobytes())
    print("q",q,"marked residual thresholds",
          [int(np.sum(levels[q-1]>=t)) for t in (1,2,3,4)],
          "elapsed",round(time.monotonic()-start,1),flush=True)

def totals():
    t=np.minimum(4,levels.sum(axis=0)); t=np.maximum(t,t[swap])
    return t
def hist(t): return np.bincount(t[cases[:,0]<=cases[:,1]].astype(int),minlength=5).tolist()
print("Elementary rational dimension completion; unordered histogram",hist(totals()),
      "different forced-zero masks",dimension.cache_info().currsize,flush=True)

# Complete sparse residual faces. Every accepted LP proposal is an actual
# integer auxiliary hive; all dimension directions come from its exact
# zero mask. Never interpret numerical infeasibility as an exclusion.
from fractions import Fraction
from math import lcm
ub=np.column_stack((-R,np.eye(63))); obj=np.r_[np.zeros(36),-np.ones(63)]
bd=[(0,0) if p in ((0,0),(7,0),(0,7)) else (None,None) for p in V]+[(0,1)]*63
PI=R[:,inner].astype(np.int64)
@lru_cache(None)
def null_dim(W):
    # Integer row operations for the exact dimension of this kernel.
    a=PI[list(ibits(W))].tolist()
    t=0
    from math import gcd
    for j in range(15):
        u=next((i for i in range(t,len(a)) if a[i][j]),None)
        if u is None: continue
        a[t],a[u]=a[u],a[t]
        for i in range(t+1,len(a)):
            if not a[i][j]: continue
            r=[a[t][j]*b-a[i][j]*c for b,c in zip(a[i],a[t])]
            g=gcd(*r); a[i]=[x//g for x in r] if g else r
        t+=1
    return min(3,15-t)
@lru_cache(None)
def complete(W):
    d=dimension(W)
    if d==3 or d==null_dim(W): return d
    ids=list(ibits(W))
    res=linprog(obj,A_ub=ub,b_ub=np.zeros(63),
                A_eq=np.column_stack((R[ids],np.zeros((len(ids),63)))) if ids else None,
                b_eq=np.zeros(len(ids)) if ids else None,bounds=bd,method="highs")
    if res.x is None: return d
    fr=[Fraction(float(x)).limit_denominator(10000) for x in res.x[:36]]
    den=lcm(*(x.denominator for x in fr))
    if den>10**6: return d
    h=np.array([int(x*den) for x in fr],dtype=np.int64)
    z=R@h
    if np.any(z<0) or np.any(z[ids]): return d
    dim=null_dim(mask(z==0))
    stats["verified optimal-face proposals"]+=1
    digest.update(W.to_bytes(8,"little")+h.tobytes())
    return max(d,dim)
for q,u,sel,ws in pending:
    if time.monotonic()-start>257: break
    ix2=np.flatnonzero(totals()[sel]<4)
    if not len(ix2): continue
    w,inv=np.unique(ws[ix2],return_inverse=True)
    ds=[]
    for r in w:
        ds.append(complete(int(r)) if time.monotonic()-start<257 else dimension(int(r)))
    j=sel[ix2]
    levels[q-1,j]=np.maximum(levels[q-1,j],1+np.asarray(ds,dtype=np.uint8)[inv])
out=totals()
print("Final marked residual histogram, unordered:",hist(out))
# Separate the part that does not need the previously reported rank-7
# classification. d>=2 implies c>=3 by the proved c=1 and c=2 theorems.
v=np.minimum(levels,3).sum(axis=0); v=np.minimum(4,np.maximum(v,v[swap]))
print("Without using rank-seven c=3 classification:",hist(v))
print("Remaining sample (positive gap masks, NOT a coefficient-three example):",
      cases[np.flatnonzero((out<4)&(cases[:,0]<=cases[:,1]))[:1]].tolist(),
      "statistics",dict(stats),"replay SHA256",digest.hexdigest(),
      "seconds",round(time.monotonic()-start,1))
```
