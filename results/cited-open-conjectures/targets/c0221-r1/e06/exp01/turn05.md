```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np

p=65537
w=(8,7)
res=(0,0,1,2)
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def raisej(B,j,d):
    return B[:j]+((B[j][0]+d[0],B[j][1]+d[1]),)+B[j+1:]
def matrices(eps):
    def fold(B):
        if B[0]>B[1]: return (B[1],B[0])+B[2:],eps
        return B,0 if eps<0 and B[0]==B[1] else 1
    @lru_cache(None)
    def labels(v):
        def rec(B,t):
            j=len(B)
            if j==3:
                if sum(t)%3==2: yield B+(t,)
                return
            for z in product(range(t[0]+1),range(t[1]+1)):
                if sum(z)%3!=res[j]: continue
                if j==1 and (B[0]>z or B[0]==z and eps<0): continue
                yield from rec(B+(z,),sub(t,z))
        return sorted(rec((),v))
    ds=sorted((d for d in product(range(9),range(8)) if sum(d)>0 and sum(d)%3==0),
              key=lambda d:(sum(d),d))
    tar=labels(w); ti={B:i for i,B in enumerate(tar)}
    dom=[(d,B) for d in ds for B in labels(sub(w,d))]; di={x:i for i,x in enumerate(dom)}
    marks={}
    C=np.zeros((len(tar),len(dom)),dtype=np.int64)
    Fdata=[]
    for i,(d,B) in enumerate(dom):
        for j in range(4):
            A=raisej(B,j,d); X,s=fold(A)
            if s: C[ti[X],i]+=s
            if j==0: Y,t=(0,A),1
            elif j==1: Y,t=(0,(A[1],A[0])+A[2:]),eps
            else: Y,t=(j,X),s
            if t:
                Fdata.append((marks.setdefault(Y,len(marks)),i,t))
    F=np.zeros((len(marks),len(dom)),dtype=np.int64)
    for k,i,t in Fdata: F[k,i]+=t
    K=[]
    for d,e in combinations(ds,2):
        v=sub(sub(w,d),e)
        if min(v)<0: continue
        for B in labels(v):
            k=np.zeros(len(dom),dtype=np.int64)
            for a,b,sg in ((d,e,1),(e,d,-1)):
                for j in range(4):
                    X,s=fold(raisej(B,j,b))
                    if s: k[di[a,X]]+=sg*s
            if np.any(k):
                assert not np.any(C@k)
                K.append(k)
    return C,F,F@np.array(K,dtype=np.int64).T,dom

def profile(M,back=False):
    a=M%p; perm=np.arange(a.shape[0]); J=[]; det=1
    for j in range(a.shape[1]):
        k=len(J)
        nz=np.flatnonzero(a[k:,j])
        if not len(nz): continue
        i=k+nz[0]
        if i!=k:
            a[[k,i]]=a[[i,k]]; perm[[k,i]]=perm[[i,k]]
        d=int(a[k,j]); det=det*d%p; J.append(j)
        a[k,j:]=a[k,j:]*pow(d,-1,p)%p
        ix=k+1+np.flatnonzero(a[k+1:,j])
        if len(ix):
            a[ix,j:]=(a[ix,j:]-a[ix,j,None]*a[k,j:])%p
        if len(J)==a.shape[0]: break
    if back:
        for i in reversed(range(len(J))):
            j=J[i]; ix=np.flatnonzero(a[:i,j])
            if len(ix): a[ix,j:]=(a[ix,j:]-a[ix,j,None]*a[i,j:])%p
    return list(perm[:len(J)]),J,det,a[:len(J)]

for eps in [1,-1]:
    C,F,FK,dom=matrices(eps)
    R,J,dC,A=profile(C,True)
    _,JF,dF,_=profile(F)
    _,JK,dK,_=profile(FK)
    print("swap",eps,"pivot minors mod 65537, as (size,det) in pivot order:",
          "C",(len(J),dC),"Phi",(len(JF),dF),"PhiK",(len(JK),dK),flush=True)
    if eps>0: continue
    H=sorted(set(range(C.shape[1]))-set(J))
    # v_h=e_h-E_J*C[R,J]^{-1} C[R,h], defined over Q. Its denominator
    # is a unit modulo p. A[:,h] gives precisely those coordinates mod p.
    FN=(F[:,H]-F[:,J]@A[:,H])%p
    cat=np.column_stack((FK,FN))
    _,JC,dCat,_=profile(cat)
    extra=[H[j-FK.shape[1]] for j in JC if j>=FK.shape[1]]
    print("modular minor of [PhiK | Phi(v_h)]:",len(JC),dCat,
          "extra zero-based h",extra,flush=True)
    for h in extra: print("  h",h,"slot",dom[h])
    assert len(extra)==8 and len(J)==344 and len(JK)==224 and len(JC)==232
```
