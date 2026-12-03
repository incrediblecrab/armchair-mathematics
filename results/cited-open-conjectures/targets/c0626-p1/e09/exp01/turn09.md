```python
import base64, itertools as it, math, zlib
from collections import Counter
from functools import lru_cache
import numpy as np

# Replace the auxiliary enumeration of caps of size <=9 and the use of
# Kneser's theorem by a recursive lower bound from affine hyperplane cuts.
# This is an independent audit of the two decisive high-rank exclusions.
@lru_cache(None)
def flag(m,d):
    if d==0: return (1,1) if m==1 else None
    if not d+1<=m<=(2 if d==1 else 4 if d==2 else 11): return None
    ans=[]
    for a in range(d,m):
        F=flag(a,d-1)
        if F is None: continue
        for b in range((m-a)//2+1):
            c=m-a-b
            B=weak(b,d-1); C=weak(c,d-1)
            if B is None or C is None: continue
            L=np.zeros((m+1,3),int)
            for x,y,z in it.product(range(a+1),range(b+1),range(c+1)):
                j=x+y+z; q=(y-z)%3
                L[j,q]=max(L[j,q],F[x],B[y],C[z])
            ans.append(L.sum(1))
    if not ans: return None
    v=np.min(ans,axis=0)
    # A size-m cap contains at most one parallelogram on any given
    # triple: the triple's affine plane contains at most four cap points.
    # A cap five-set thus has at most one equal-pair-sum collision.
    for j in range(1,m):
        v[j]=max(v[j],m-j+1,j+1,
                 9 if m>=5 and 2<=j<=m-2 else 0)
    return tuple(map(int,v))
@lru_cache(None)
def weak(m,d):
    if m==0: return (1,)
    opts=[a for r in range(d+1) if (a:=flag(m,r)) is not None]
    return tuple(map(int,np.min(opts,axis=0))) if opts else None

print("elementary affine-flag bounds:",[weak(m,7) for m in range(5,12)],flush=True)
def parts(v): return it.product(*(range(x+1) for x in v))
def sub(v,g): return tuple(a-b for a,b in zip(v,g))
def bound(v,g,d):
    return max(weak(a,d)[b] for a,b in zip(v,g))
@lru_cache(None)
def profiles(v,d):
    bs=list(parts(v)); ind={b:i for i,b in enumerate(bs)}
    size=np.array([sum(b) for b in bs])
    col=np.array([sum(i*m for i,m in enumerate(b))%len(v) for b in bs])
    opp=np.array([ind[sub(v,b)] for b in bs])
    req=np.array([bound(v,b,d) for b in bs])
    rules=[]
    for i,b in enumerate(bs):
        for g in parts(b):
            k=sub(b,g)
            if any(g) and any(k) and g<=k:
                rules.append((i,ind[g],ind[k],bound(b,g,d)))
    return size,col,opp,req,np.array(rules).T

def layers(S):
    D=np.zeros((len(S)+1,H),bool); D[0,0]=True
    for i,x in enumerate(S): D[1:i+2]|=D[:i+1,A[N[x]]]
    return D
prime=7681
r=next(y for y in range(2,prime) if (y*y+y+1)%prime==0)
def ft(B,inv=False):
    a=np.asarray(B,dtype=np.int64).copy().reshape(-1,H)
    o,s=(r*r%prime,r) if inv else (r,r*r%prime)
    for k in P:
        t=a.reshape(len(a),-1,3,k)
        x,y,z=t[:,:,0],t[:,:,1],t[:,:,2]
        t[:]=np.stack(((x+y+z)%prime,(x+o*y+s*z)%prime,(x+s*y+o*z)%prime),axis=2)
    return a*pow(H,-1,prime)%prime if inv else a
def closure(D,opp,req,rules,w):
    out,left,right,need=rules
    mirror=A[w,N]; D=D.copy()
    D[0]=False; D[0,0]=True
    D&=D[opp][:,mirror]
    while True:
        sizes=D.sum(1)
        if np.any(sizes<req): return None
        ii=np.flatnonzero(sizes[left]+sizes[right]-H<need)
        if not len(ii): return D
        F=ft(D); E=D.copy()
        for b in np.array_split(ii,(len(ii)+47)//48):
            C=ft(F[left[b]]*F[right[b]]%prime,True)
            np.logical_and.at(E,out[b],C>=need[b,None])
        E&=E[opp][:,mirror]
        if np.array_equal(D,E): return D
        D=E

def rank7_pair_test(D):
    # For marked x,y, each j-sum b of the other nine must simultaneously
    # put b, b+x, b+y and b+x+y in the appropriate domains.
    X=np.flatnonzero(D[1])
    for j,nj in enumerate(weak(10,7)):
        if len(X)<11: return False
        J=np.flatnonzero(D[j])
        X=X[D[j+1,A[np.ix_(X,J)]].sum(1)>=nj]
    for i,x in enumerate(X[:-10]):
        Y=X[i+1:]; Y=Y[D[2,A[x,Y]]]
        for j in (4,3,2,1,5):
            if len(Y)<10: break
            J=np.flatnonzero(D[j]&D[j+1,A[x]])
            xy=A[x,Y]
            good=(D[j+1,A[np.ix_(Y,J)]] & D[j+2,A[np.ix_(xy,J)]]).sum(1)>=weak(9,7)[j]
            Y=Y[good]
        if len(Y)>=10: return True
    return False

enc={6:"c-nJd3S!D&3}UKd2x3~#^qJukkR1TT6+nIxV+P}TplmsiznAed!&8RO3=BZ_RG=O)pu8`TE(P*Efa;b5)y0F<0!^`Cy2g~ic#UZ-kp2Wzw*@F31ymOXr0sxsGZ5zi)m;SQB|tTMfI8cN>I#77Xfmv4S_c#Z02!1fQ2",
     7:"c-p(k^o`Aeg_om=LzX>>ql*IoChG&!"}
for d,blob in enc.items():
    P=3**np.arange(d); H=3**d; n=3**(7-d)
    V=np.arange(H)[:,None]//P%3; A=np.zeros((H,H),np.int16)
    for i,k in enumerate(P):
        x=V[:,i].astype(np.int16); A+=(x[:,None]+x)%3*np.int16(k)
    N=(-V%3@P).astype(np.int16)
    bary=np.column_stack(((1-V.sum(1))%3,V))
    extras=np.frombuffer(zlib.decompress(base64.b85decode(blob)),'<u2').reshape(-1,8-d)
    vs=[(11,)] if d==7 else [(a,b,11-a-b) for a in range(12) for b in range((11-a)//2+1)]
    agg=Counter(); surviving=[]
    for i,extra in enumerate(extras):
        u=(0,*map(int,P),*map(int,extra)); R=layers(u+u); su=0
        for x in u: su=A[su,x]
        Q=np.ones((12,n,H),bool)
        for x,y in it.combinations(set(u),2): Q[1,0,N[A[x,y]]]=False
        for c,k in Counter(u).items():
            if k<2: continue
            m=2*k; rest=tuple(x for x in u+u if x!=c)
            blocks=[(t,(0,c,N[c])[t%3],rest) for t in range(max(1,6-m),m+2)]
            blocks.extend((t,0,rest+(c,)*(m-3)) for t in (3,6))
            for t,target,seq in blocks:
                L=layers(seq)
                for j in range(t+1): Q[j,0]&=~L[t-j,A[target,N]]
        hs=np.flatnonzero(~R[14])
        B=bary[N[hs]].copy()
        rows=bary[list(extra)].T
        for row in set(map(tuple,rows)):
            ix=np.flatnonzero((rows==row).all(1))
            B[:,ix]=np.sort(B[:,ix],axis=1)
        hs=np.unique(N[B[:,1:]@P])
        for q in range(n):
            pv=[v for v in vs if sum(j*m for j,m in enumerate(v))%n==q]
            for h in hs if q==0 else [0]:
                T=Q.copy(); w=A[h,su]
                T[:,0]&=~R[15:3:-1,N]
                T[:,q]&=~R[14:2:-1,A[h,N]]
                T&=T[::-1,(q-np.arange(n))%n][:,:,A[w,N]]
                sizes=T.sum(2)
                for v in pv:
                    size,col,opp,req,rules=profiles(v,d)
                    if np.any(sizes[size,col]<req): continue
                    agg["initial"]+=1
                    D=closure(T[size,col],opp,req,rules,w)
                    if D is None: continue
                    agg["consistent"]+=1
                    if d==7 and not rank7_pair_test(D): continue
                    surviving.append((i,int(h),v))
    print("dimension",d,dict(agg),"survivors",surviving,flush=True)
```
