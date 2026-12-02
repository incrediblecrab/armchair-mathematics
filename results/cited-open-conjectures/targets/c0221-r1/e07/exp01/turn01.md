```python
import os, tempfile, time
path = os.path.join(tempfile.mkdtemp(prefix="alt4_"), "experiment.py")
src = r'''
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
import numpy as np
from math import comb

P = 65537
m = 17
residues = [(0,1,2,4,8,16), (0,3,5,7,11,13), (0,1,1,1,1,1)]

@lru_cache(None)
def comps(t,n=6):
    if n==1: return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comps(t-i,n-1))

def shift(u,j,k):
    v=list(u); v[j]+=k
    return tuple(v)

def add(v,i,c):
    a=v.get(i,0)+c
    if a: v[i]=a
    else: v.pop(i,None)

def axpy(v,c,w):
    for i,a in w.items(): add(v,i,c*a)

def insert(E,v):
    while v:
        i=max(v); c=v[i]
        if i not in E:
            if c==-1: v={a:-b for a,b in v.items()}
            elif c!=1: v={a:Fraction(b,c) for a,b in v.items()}
            E[i]=v
            return
        axpy(v,-c,E[i])

@lru_cache(None)
def quotient(t):
    # After eliminating the shifted exterior generator at column 0 with
    # the k=1 slot, use oriented complements h in {1,...,5}.
    raw=[(h,u) for h in range(1,6) for u in comps(t)]
    ix={x:i for i,x in enumerate(raw)}
    E={}
    for k in range(2,t+1):
        for h,j in combinations(range(1,6),2):
            for u in comps(t-k):
                v={}
                for a,b,sg in [(h,j,1),(j,h,-1)]:
                    add(v,ix[a,shift(u,b,k)],sg)
                    add(v,ix[a,shift(shift(u,b,1),0,k-1)],-sg)
                insert(E,v)
    free=[i for i in range(len(raw)) if i not in E]
    norm=[]; fi={i:a for a,i in enumerate(free)}
    for i in range(len(raw)):
        if i not in E: norm.append({fi[i]:1}); continue
        v={}
        for j,c in E[i].items():
            if j!=i: axpy(v,-c,norm[j])
        assert all(int(x)==x for x in v.values())
        norm.append({j:int(x) for j,x in v.items()})
    return ix,[raw[i] for i in free],norm

def columns(t):
    ix,free,norm=quotient(t)
    slots=[]
    for k in range(1,t+1):
        # Pure slots descend to the exterior quotient by the commutator.
        for h,u in quotient(t-k)[1]:
            slots.append((k,h,u,[norm[ix[h,shift(u,j,k)]] for j in range(6)]))
    return len(free), slots

def matrices(t):
    N,slots=columns(t)
    C=np.zeros((N,len(slots)),np.int64)
    A=[C.copy() for r in residues]
    E={}
    for col,(k,h,u,terms) in enumerate(slots):
        v={}
        for j,w in enumerate(terms):
            axpy(v,1,w)
            for i,c in w.items():
                C[i,col]+=c
                for l,r in enumerate(residues):
                    A[l][i,col]+=c*(1+r[j]+m*(u[j]+k*(j in (0,h))))
        insert(E,v)
    return C,A,len(E)

def modrank(M,p=P):
    # Pivot minor in the chosen row order after the indicated row swaps.
    B=M.copy(); b=0; det=1
    for j in range(B.shape[1]):
        a=B[b:,j]%p
        nz=np.flatnonzero(a)
        if not len(nz): continue
        i=b+int(nz[0])
        if i!=b: B[[b,i]]=B[[i,b]]
        c=int(B[b,j]%p); det=det*c%p
        row=(B[b,j:]%p)*pow(c,-1,p)%p
        ids=np.flatnonzero(B[b+1:,j]%p)+b+1
        if len(ids):
            B[ids,j:]-=(B[ids,j]%p)[:,None]*row[None,:]
        b+=1
        if b==B.shape[0]: break
    return b,det
'''
open(path,"x").write(src)
print("Reusable helper:",path,flush=True)
exec(compile(src,path,"exec"))
for t in range(2,7):
    start=time.monotonic()
    C,A,exact=matrices(t)
    R0=modrank(C)
    R1=[modrank(M) for M in A]
    print("t,D,raw,ext_quot,columns,rank_Q(0),mod(rank,minor)[0;1x3],seconds:",
          t,27+17*t,10*comb(t+5,5)+5*(comb(t+5,5)-comb(t+4,4)),
          *C.shape,exact,R0,R1,round(time.monotonic()-start,2),flush=True)
```

