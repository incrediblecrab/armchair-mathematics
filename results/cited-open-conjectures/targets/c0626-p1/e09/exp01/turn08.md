```python
import base64, itertools as it, zlib
from collections import Counter
from functools import lru_cache
import numpy as np

# Audit the two high-dimensional exclusions with one rule. If a candidate
# b-subset sums to z, each distinct g-subset sum of those same points
# supplies a distinct decomposition z=x+(z-x) at profiles g and b-g.
enc = {
    6: "c-nJd3S!D&3}UKd2x3~#^qJukkR1TT6+nIxV+P}TplmsiznAed!&8RO3=BZ_RG=O)pu8`TE(P*Efa;b5)y0F<0!^`Cy2g~ic#UZ-kp2Wzw*@F31ymOXr0sxsGZ5zi)m;SQB|tTMfI8cN>I#77Xfmv4S_c#Z02!1fQ2",
    7: "c-p(k^o`Aeg_om=LzX>>ql*IoChG&!",
}
def parts(v):
    return it.product(*(range(m+1) for m in v))
def sub(v,g):
    return tuple(a-b for a,b in zip(v,g))
def elementary(v,g):
    return max(max(t+1,m-t+1) if 0<t<m else 1 for m,t in zip(v,g))

@lru_cache(None)
def profiles(v):
    B=list(parts(v)); ind={b:i for i,b in enumerate(B)}
    size=np.array([sum(b) for b in B])
    col=np.array([sum(i*m for i,m in enumerate(b))%len(v) for b in B])
    opp=np.array([ind[sub(v,b)] for b in B])
    req=np.array([elementary(v,b) for b in B])
    rules=[]
    for i,b in enumerate(B):
        for g in parts(b):
            k=sub(b,g)
            if any(g) and any(k) and g<=k:
                rules.append((i,ind[g],ind[k],elementary(b,g)))
    return size,col,opp,req,np.array(rules).T

prime=7681
omega=next(y for y in range(2,prime) if (y*y+y+1)%prime==0)
def ft(B, inv=False):
    a=np.asarray(B,dtype=np.int64).copy().reshape(-1,H)
    r,s=(omega*omega%prime,omega) if inv else (omega,omega*omega%prime)
    for k in P:
        t=a.reshape(len(a),-1,3,k)
        x,y,z=t[:,:,0],t[:,:,1],t[:,:,2]
        t[:]=np.stack(((x+y+z)%prime,(x+r*y+s*z)%prime,(x+s*y+r*z)%prime),axis=2)
    return a*pow(H,-1,prime)%prime if inv else a

def layers(S):
    D=np.zeros((len(S)+1,H),bool); D[0,0]=True
    for i,x in enumerate(S):
        D[1:i+2]|=D[:i+1,A[N[x]]]
    return D

def propagate(D,opp,req,rules,w):
    out,left,right,need=rules
    mirror=A[w,N]
    D=D.copy()
    D[0]=False; D[0,0]=True
    D&=D[opp][:,mirror]
    rounds=0
    while True:
        sizes=D.sum(1)
        if np.any(sizes<req): return False,rounds
        ii=np.flatnonzero(sizes[left]+sizes[right]-H<need)
        if not len(ii): return True,rounds
        F=ft(D); E=D.copy()
        for b in np.array_split(ii,(len(ii)+47)//48):
            C=ft(F[left[b]]*F[right[b]]%prime,True)
            np.logical_and.at(E,out[b],C>=need[b,None])
        E&=E[opp][:,mirror]
        rounds+=1
        if np.array_equal(D,E): return True,rounds
        D=E

for d,blob in enc.items():
    P=3**np.arange(d); H=3**d; n=3**(7-d)
    V=np.arange(H)[:,None]//P%3; A=np.zeros((H,H),np.int16)
    for i,k in enumerate(P):
        x=V[:,i].astype(np.int16); A+=(x[:,None]+x)%3*np.int16(k)
    N=(-V%3@P).astype(np.int16)
    bary=np.column_stack(((1-V.sum(1))%3,V))
    extras=np.frombuffer(zlib.decompress(base64.b85decode(blob)),'<u2').reshape(-1,8-d)
    vs=[(11,)] if d==7 else [(a,b,11-a-b) for a in range(12) for b in range((11-a)//2+1)]
    agg=Counter(); residual=Counter()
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
        for r in set(map(tuple,rows)):
            ix=np.flatnonzero((rows==r).all(1))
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
                    size,col,opp,req,rules=profiles(v)
                    if np.any(sizes[size,col]<req): continue
                    agg["initial"]+=1
                    ok,r=propagate(T[size,col],opp,req,rules,w)
                    agg["max rounds"]=max(agg["max rounds"],r)
                    if ok: residual[i]+=1
    print("dimension",d,"using only elementary distinct-sum bounds:",
          dict(agg),"fixed-point survivors by core",dict(residual),flush=True)
```
