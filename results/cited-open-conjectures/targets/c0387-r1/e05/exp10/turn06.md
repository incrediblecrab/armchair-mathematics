```python
import os
for var in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","BLIS_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[var]="1"
from itertools import permutations
from math import comb
from functools import lru_cache
import numpy as np

# Finite bridge to the all-length tails. Cut each word in half and enclose
# both halves separately, conditioning on their switch counts. If necessary
# also fix the p letters nearest the cut on each side.
tails={6:47,7:59,8:71}
data=[]
for k in range(9):
    z=2*k
    Q=[(a,b,z-a-b) for a in range(z//3+1) for b in range(a,(z-a)//2+1)]
    idx={q:i for i,q in enumerate(Q)}
    K=np.zeros((len(Q),len(Q)))
    X=np.zeros((len(Q),z+1))
    C,M=X.copy(),X.copy()
    for i,(a,b,c) in enumerate(Q):
        for u in range(a+1):
            for v in range(b+1):
                for w in range(c+1):
                    X[i,u+v+w]+=1
                    K[i,idx[tuple(sorted((u+b-v,v+c-w,w+a-u)))]]+=1
        orders=set(permutations((a,b,c)))
        C[i]=len(orders)*X[i]
        for x,y,t in orders:
            M[i,x:x+t+1]+=(x+1)*(y+1)
    D=K.sum(axis=1)
    data.append((K,D,X[None],np.stack((C,M))))
    assert X.size*2**40<2**53 and max(K.sum(axis=0).max(),D.max())*2**20<2**53

# An endpoint is stored as integer mantissa times 2^e, with outward rounding.
# All matrix operands, products and partial sums are exact binary64 integers
# by the bounds above. Exponent alignment uses exact binary shifts.
def norm(V,e,up):
    mx=V.max(axis=(1,2))
    inc=np.maximum(0,np.frexp(mx)[1]-20)
    V=(np.ceil if up else np.floor)(np.ldexp(V,-inc[:,None,None]))
    assert np.all(V<=2**20)
    return V,e+inc

def split(k,side,Z,up):
    V,e=Z
    K,D,_,_=data[k]
    T=K.T if side else K
    return norm(V*D[None,:,None],e,up),norm(T@V,e,up)

def cat(*items):
    return tuple(np.concatenate(xs,axis=0) for xs in zip(*items))

def sl(Z,s):
    return Z[0][s],Z[1][s]

def merge(A,B,up):
    e=np.maximum(A[1],B[1])
    rnd=np.ceil if up else np.floor
    v=[rnd(np.ldexp(V,(f-e)[:,None,None])) for V,f in (A,B)]
    return (np.maximum if up else np.minimum)(*v),e

@lru_cache(None)
def level(k,side,depth,up):
    stride=1+side
    if depth==0:
        V=data[k][2+side]
        return V,np.zeros(stride,dtype=np.int32)
    R,S=split(k,side,level(k,side,depth-1,up),up)
    if depth==1:
        return cat(R,S)
    return cat(sl(R,slice(stride)),merge(sl(R,slice(stride,None)),
               sl(S,slice(None,-stride)),up),sl(S,slice(-stride,None)))

def sectors(k,side,depth,p,up):
    p=min(p,depth)
    A=level(k,side,depth-p,up)
    for _ in range(p):
        A=cat(*split(k,side,A,up))
    V,e=A
    return np.ascontiguousarray(V.reshape(len(e),-1)),e

def contract(k,n,p,up):
    a,b=n//2,(n-1)//2
    L,l=sectors(k,0,a,p,up)
    R,r=sectors(k,1,b,p,up)
    m=(L@R.T).astype(np.int64)
    return m.astype(object) << (l[:,None]+r[None,:])

def coeff(d,s,i,l):
    return (-1)**l*sum(comb(d+2,a)*comb(s-2*i+l-a,l-a) for a in range(l+1))

# At small mass no rounding should occur in this direct count.
assert contract(1,2,0,False)[1,0]==contract(1,2,0,True)[1,0]==96
pending={(i,n) for i,t in tails.items() for n in range(13,t)}
for p in range(6):
    refined=set()
    worst={}
    for n in sorted({n for _,n in pending}):
        active=[i for i in tails if (i,n) in pending]
        vals={}
        for i in active:
            d,s=4+3*n,2+3*n
            result=0
            for l in range(i+1):
                key=i-l,bool(l%2)
                if key not in vals:
                    vals[key]=contract(key[0],n,p,key[1])
                result=result+coeff(d,s,i,l)*vals[key]
            if result.min()<=0:
                refined.add((i,n))
                worst.setdefault(i,[]).append((n,int(np.count_nonzero(result<=0))))
    pending=refined
    print("fixed cut letters per half",p,"remaining length/sector counts",
          {i:(len(v),sum(x[1] for x in v),v[:4],v[-1]) for i,v in worst.items()},flush=True)
    if not pending:
        break
print("unresolved (i,n)",sorted(pending))
```
