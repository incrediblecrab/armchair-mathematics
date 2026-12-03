```python
import base64, zlib, itertools as it, time
from functools import lru_cache
from collections import Counter
import numpy as np

P=3**np.arange(6); H=729
V=np.arange(H)[:,None]//P%3
A=np.zeros((H,H),np.int16)
for i,p in enumerate(P):
    x=V[:,i].astype(np.int16); A+=(x[:,None]+x)%3*np.int16(p)
N=(-V%3@P).astype(np.int16)
def layers(seq):
    R=np.zeros((len(seq)+1,H),bool); R[0,0]=1
    for i,x in enumerate(seq): R[1:i+2]|=R[:i+1,A[N[x]]]
    return R
def total(seq):
    s=0
    for x in seq: s=int(A[s,x])
    return s
def hreps(u,hs):
    C=V[list(u[7:])]
    E=np.column_stack(((1-C.sum(1))%3,C)).T
    groups={}
    for i,r in enumerate(E): groups.setdefault(tuple(r),[]).append(i)
    B=np.column_stack(((1-V.sum(1))%3,V))[N[hs]]
    for g in groups.values(): B[:,g]=np.sort(B[:,g],axis=1)
    return np.unique(N[B[:,1:]@P])

# Exact ternary-group convolution; counts of pairs at each sum are at
# most H, strictly below the prime. Every transform stays in int64.
prime=7681
omega=next(y for y in range(2,prime) if (y*y+y+1)%prime==0)
om2=omega*omega%prime
invH=pow(H,-1,prime)
def ft(B,inv=False):
    a=np.asarray(B,dtype=np.int64).copy().reshape(-1,H)
    r,s=(om2,omega) if inv else (omega,om2)
    for stride in P:
        t=a.reshape(len(a),-1,3,stride)
        x,y,z=t[:,:,0],t[:,:,1],t[:,:,2]
        t[:]=np.stack(((x+y+z)%prime,(x+r*y+s*z)%prime,(x+s*y+r*z)%prime),axis=2)
    return a*invH%prime if inv else a
rng=np.random.default_rng(42)
test=rng.integers(0,2,(2,H)).astype(bool)
assert np.array_equal(ft(np.prod(ft(test),axis=0)%prime,True)[0],
    np.bincount(A[np.ix_(*[np.flatnonzero(i) for i in test])].ravel(),minlength=H))

L=((1,),(1,1),(1,2,1),(1,3,3,1),(1,4,5,4,1),(1,5,9,9,5,1),
   (1,6,12,14,12,6,1),(1,7,16,20,20,16,7,1),(1,8,18,20,27,20,18,8,1),
   (1,9,18,26,27,27,26,18,9,1),(1,10,18,26,27,27,27,26,18,10,1),
   (1,11,18,26,27,27,27,27,26,18,11,1))
@lru_cache(None)
def bound(m,t):
    # The t-profile sumset is the sum of three restricted sumsets
    # inside H. Apply Kneser with the actual stabilizer size (a power of 3).
    b=[L[n][j] for n,j in zip(m,t)]
    return min((sum((x+k-1)//k for x in b)-2)*k for k in (1,3,9,27,81,243,729))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def parts(v): return it.product(*(range(n+1) for n in v))
@lru_cache(None)
def profile(v):
    B=list(parts(v)); ind={b:i for i,b in enumerate(B)}
    size=np.array([sum(b) for b in B])
    col=np.array([(b[1]-b[2])%3 for b in B])
    opp=np.array([ind[sub(v,b)] for b in B])
    req=np.array([bound(v,b) for b in B])
    rules=[]
    for i,b in enumerate(B):
        for g in parts(b):
            d=sub(b,g)
            if not any(g) or not any(d) or g>d: continue
            rules.append((i,ind[g],ind[d],bound(b,g)))
    return size,col,opp,req,np.array(rules).T
def extra(u):
    Q=np.ones((12,3,H),bool)
    for x,y in it.combinations(set(u),2): Q[1,0,N[A[x,y]]]=0
    for c,k in Counter(u).items():
        if k<2: continue
        m=2*k; rest=tuple(x for x in u+u if x!=c)
        for t,target,seq in (
             [(t,(0,c,N[c])[t%3],rest) for t in range(max(1,6-m),m+2)]+
             [(t,0,rest+(c,)*(m-3)) for t in (3,6)]):
            D=layers(seq)
            for j in range(t+1): Q[j,0]&=~D[t-j,A[target,N]]
    return Q
def propagate(v,T,w):
    size,col,opp,req,(b,g,d,need)=profile(v)
    D=T[size,col].copy()
    D[0]=False; D[0,0]=True
    mirror=A[w,N]
    D&=D[opp][:,mirror]
    rounds=0
    while True:
        counts=D.sum(1)
        if np.any(counts<req): return False,rounds
        # If both summands are dense, the elementary intersection bound
        # already assures this particular rule cannot delete any target.
        active=np.flatnonzero(counts[g]+counts[d]-H<need)
        if not len(active): return True,rounds
        F=ft(D); new=D.copy()
        for ids in np.array_split(active,(len(active)+63)//64):
            conv=ft(F[g[ids]]*F[d[ids]]%prime,True)
            np.logical_and.at(new,b[ids],conv>=need[ids,None])
        new&=new[opp][:,mirror]
        rounds+=1
        if np.array_equal(new,D): return True,rounds
        D=new

enc="c-nJd3S!D&3}UKd2x3~#^qJukkR1TT6+nIxV+P}TplmsiznAed!&8RO3=BZ_RG=O)pu8`TE(P*Efa;b5)y0F<0!^`Cy2g~ic#UZ-kp2Wzw*@F31ymOXr0sxsGZ5zi)m;SQB|tTMfI8cN>I#77Xfmv4S_c#Z02!1fQ2"
extras=np.frombuffer(zlib.decompress(base64.b85decode(enc)),dtype='<u2').reshape(-1,2)
vs=[(a,b,11-a-b) for a in range(12) for b in range((11-a)//2+1)]
start=time.monotonic(); survivors=[]; allstats=Counter()
for i,c in enumerate(extras):
    u=(0,*map(int,P),*map(int,c)); R=layers(u+u); Q=extra(u); su=total(u)
    hs=hreps(u,np.flatnonzero(~R[14]))
    stats=Counter(); out=[]
    for v in vs:
        qs=(v[1]-v[2])%3
        size,col,opp,req,rules=profile(v)
        if np.any(req[col==0]>H-R[15-size[col==0]].sum(1)): continue
        for h in hs if qs==0 else [0]:
            w=int(A[h,su])
            T=Q.copy()
            T[:,0]&=~R[15:3:-1,N]
            T[:,qs]&=~R[14:2:-1,A[h,N]]
            T&=T[::-1,(qs-np.arange(3))%3][:,:,A[w,N]]
            if np.any(T.sum(2)[size,col]<req): continue
            stats["initial"]+=1
            ok,rounds=propagate(v,T,w)
            stats["maxrounds"]=max(stats["maxrounds"],rounds)
            if ok: out.append((v,int(h)))
    if stats:
        allstats["initial"]+=stats["initial"]; allstats["fixed point"]+=len(out)
        survivors.extend((i,v,h) for v,h in out)
        print("core",i,dict(stats),"survive",len(out),"examples",out[:4],
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("totals",dict(allstats),"remaining",survivors,flush=True)
```
