```python
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np

# Glue two arbitrary affine-rank-three marks along their actual
# intersection, rather than demanding coverage before the gluing map.
marks=[[0,1,3,9,0,1,3,9,13],[0,1,3,9,0,1,3,10,12],
       [0,1,3,9,0,1,4,10,14],[0,1,3,9,4,10,14,17,23]]
def space(a):
    w=3**np.arange(a,dtype=int)
    return w,(np.arange(3**a)[:,None]//w%3).astype(np.int16)
w,g=space(3)
add=np.stack([((g+v)%3)@w for v in g])
neg=((-g%3)@w)
def independent(bs):
    if not bs: return True
    k=len(bs)
    return len(set(((space(k)[1]@g[list(bs)]%3)@w).tolist()))==3**k

autos=[]
for A in marks:
    sites=sorted(set(A)); af=[]
    for o in sites:
        for B in permutations([i for i in sites if i!=o],3):
            M=(g[list(B)]-g[o])%3
            f=((g@M+g[o])%3)@w
            if sorted(f[A])==sorted(A):
                af.append((f,((g@M)%3)@w))
    autos.append(af)
print("local affine automorphism orders",list(map(len,autos)),flush=True)

# Product of support polynomials in the Boolean semiring. The second
# mask may be restricted to a specified degree modulo three.
mask=np.arange(1024,dtype=np.int32)
conv=np.zeros((1024,1024),np.int32)
for j in range(10):
    conv[:,(mask>>j&1)!=0] |= mask[:,None]<<j
resmask=[sum(1<<j for j in range(z,10,3)) for z in range(3)]

def charts(t,ext):
    wt,gt=space(t); E=[tuple(z) for z in permutations(range(1,27),t) if independent(z)]
    keys=[(o,)+e for o in (range(1) if ext else range(27)) for e in E]
    representatives=[]; lookup={}
    for tag,A in enumerate(marks):
        for key in keys:
            if (tag,key) in lookup: continue
            o,*e=key
            idx=len(representatives)
            for f,m in autos[tag]:
                im=(0 if ext else int(f[o]),)+tuple(int(m[z]) for z in e)
                lookup[tag,im]=idx
            basis=e.copy()
            for z in (1,3,9):
                if independent(basis+[z]): basis.append(z)
            inv=np.empty(27,int); inv[(g@g[basis]%3)@w]=np.arange(27)
            V=inv[add[neg[o],A]]
            dp=np.zeros((10,27),bool); dp[0,0]=True
            for z in V: dp[1:] |= dp[:-1][:,add[neg[z]]]
            P=((1<<np.arange(10))@dp).astype(np.int32)
            representatives.append((tag,key,V.tolist(),P))
    # A simultaneous reparametrization of the common intersection
    # does not change the glued pair. For skew flats its origin is free
    # on the linking vector, so only linear reparametrizations are needed.
    changes=[]
    for ent in product(range(3),repeat=t*t):
        m=np.array(ent,dtype=int).reshape(t,t)
        if len(set(((gt@m%3)@wt).tolist()))!=3**t: continue
        for off in (gt[:1] if ext else gt):
            perm=[]
            for tag,key,V,P in representatives:
                o,*e=key; mat=g[np.array(e,dtype=int)]
                off0=0 if ext else int(((g[o]+off@mat)%3)@w)
                hit=(off0,)+tuple(((m@mat)%3)@w)
                perm.append(lookup[tag,hit])
            changes.append(perm)
    return representatives,np.asarray(changes,dtype=int)

@lru_cache(None)
def quotient(r,c,full):
    n=2*r+3
    if c==0: return bool(full)
    if any(h%3==0 and h+2*c<=n and (c==1 or h>=9) for h in full): return True
    if c==1:
        return all(any(i+j+k in full for i in range(a+1) for j in range(b+1)
                       for k in range(j%3,n-a-b+1,3))
                   for a in range(n+1) for b in range(n-a+1))
    # With marked span >=5 the only other quotient has rank two.
    unknown=[h for h in range(1,n+1) if h not in full]
    piv={}
    for q in (1,3,9):
        for l in range(2*c+q,n+1):
            for z in range(q):
                v=np.array([(-1)**h*comb(n-h,l-h)%3 if h<=l and h%q==z else 0
                            for h in unknown+[0]],np.int16)
                while np.any(v):
                    j=int(np.flatnonzero(v)[0])
                    if j==len(unknown): return True
                    if j not in piv:
                        piv[j]=v*v[j]%3; break
                    v=(v-v[j]*piv[j])%3
    return False

def run(t,ext):
    b=6-t+ext
    reps,changes=charts(t,ext); m=len(reps)
    tried=set(); jobs=[]
    for i in range(m):
        for j in range(i,m):
            if (i,j) in tried: continue
            p,q=changes[:,i],changes[:,j]
            tried.update(zip(np.minimum(p,q).tolist(),np.maximum(p,q).tolist()))
            jobs.append((i,j))
    print("intersection dimension",t,"skew",ext,"mark span",b,
          "local charts",m,"pair orbits",len(jobs),flush=True)
    wb,gb=space(b); Q=len(gb); wt,gt=space(t)
    Z=(gb[:,:t]@wt).astype(int); v=(gb[:,t:3]@space(3-t)[0])*3**t
    u=(gb[:,3:6-t]@space(3-t)[0])*3**t
    second=[u+((gb[:,:t]-h)%3)@wt for h in gt]
    residue=np.take(resmask,gb[:,-1]) if ext else 1023
    counts=Counter(); hard=Counter(); sample={}
    for i,j in jobs:
        at,_,A,X=reps[i]; bt,_,Bc,Y=reps[j]
        spec=np.zeros(Q,np.int32)
        for k,idx in enumerate(second):
            spec |= conv[X[v+k],Y[idx]&residue]
        # Check triples as indexed objects; Boolean support alone
        # suffices for presence but not for distinguishing N_3 from 0
        # unless all splits (including the pure ones) have been included.
        if spec[0]&(1<<3):
            for r in range(max(b,6),8): counts[r,"triple"]+=1
            continue
        allk=int(np.bitwise_and.reduce(spec))
        for r in range(max(b,6),8):
            n=2*r+3; c=r-b
            full=tuple(h for h in range(3,n+1) if allk>>(h-3)&1)
            if quotient(r,c,full):
                counts[r,"complete deletion layer + quotient"]+=1; continue
            sz=[int(np.count_nonzero((spec&(1<<(h-3)))==0)) for h in range(3,n+1)]
            if not c and any(k<min(h+1,(n+1)//2) for h,k in enumerate(sz[:-1],3)):
                counts[r,"prefix site bound"]+=1; continue
            counts[r,"open"]+=1
            hkey=(r,full)
            hard[hkey]+=1
            sample.setdefault(hkey,(at,bt,A,Bc,sz))
    print("exact classification",dict(sorted(counts.items())),
          "residual full-layer signatures",dict(sorted(hard.items())),
          "first residual",next(iter(sample.items()),None),flush=True)

# Other placements of two rank-three marks have span <=4, already closed.
for t,ext in [(0,0),(0,1),(1,1),(2,1),(1,0)]:
    run(t,ext)
```
