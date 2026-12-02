```python
from functools import cache
from itertools import combinations
from math import comb, prod
from time import monotonic
import numpy as np

def profile(p,d,u):
    def V(j,e):
        return (0,2,3+int(j==e),4,4)[j.bit_count()]
    m=[sum(u[i] for i in range(4) if j>>i&1) for j in range(16)]
    return ([p*(V(j,12)+j.bit_count())+m[j] for j in range(16)]
            +[p*(4+V(j,d))+m[j] for j in range(16)])

@cache
def proper(K):
    out=[]
    j=K
    while j:
        j=(j-1)&K
        out.append(j)
    return tuple(out)

@cache
def shift_matrix(c):
    return np.array([[comb(c,v-e) if v>=e else 0 for v in range(c)]
                     for e in range(c)],dtype=object)

def size_basis(p,d,u):
    F=profile(p,d,u)
    cap=tuple(F[1<<i] for i in range(5))
    r=F[-1]; m=(r-1)//2
    bits=sum(cap)+r*(1+(2*sum(cap)).bit_length())+4
    B=1<<bits
    U=[1,1]
    for k in range(2,r+1):
        U.append(U[-1]-B*U[-2])
    signed=[(-1)**k*v for k,v in enumerate(U)]
    stride=[prod(cap[:i]) for i in range(5)]
    boolean=[1]
    for h in range(1,r+1):
        boolean.append(-sum(comb(h,j)*signed[h-j]*boolean[j] for j in range(h)))
    @cache
    def kernel(h,a):
        return sum(comb(h,k)*boolean[h-k]*signed[a+k] for k in range(h+1))
    @cache
    def flats(K,L):
        C=K^L
        I=[i for i in range(5) if C>>i&1]
        bounds=tuple(F[L|1<<i]-F[L] for i in I)
        if min(bounds)<=0:
            return {}
        v=np.indices(bounds,dtype=np.int32).reshape(len(I),-1)
        valid=np.ones(v.shape[1],dtype=bool)
        for J in (C,)+proper(C):
            if J.bit_count()>=2:
                W=[a for a,i in enumerate(I) if J>>i&1]
                valid &= v[W].sum(axis=0)<F[L|J]-F[L]
        v=v[:,valid]
        sums=v.sum(axis=0).tolist()
        offsets=(np.array([stride[i] for i in I])@v).tolist()
        out={}
        for s,k in zip(sums,offsets):
            out.setdefault(s,[]).append(k)
        return out
    @cache
    def aug(K,h):
        return {0:boolean[h]} if not K else calc(K,h,False)
    def calc(K,h,final):
        out={}
        for L in proper(K):
            for s,offsets in flats(K,L).items():
                a=F[K]-F[L]-s
                assert a>0
                temp={}
                for j in range(h+1):
                    w=signed[a-1] if final else -comb(h,j)*kernel(h-j,a)
                    for k,b in aug(L,s+j).items():
                        temp[k]=temp.get(k,0)+w*b
                for off in offsets:
                    for k,b in temp.items():
                        key=off+k
                        out[key]=out.get(key,0)+b
        return out
    raw=calc(31,0,True)
    arr=np.zeros(cap,dtype=object,order='F')
    vec=arr.ravel(order='F')
    for k,b in raw.items():
        vec[k]=b
    for i,c in enumerate(cap):
        arr=np.moveaxis(np.tensordot(shift_matrix(c),arr,axes=(1,i)),0,i)
    def unpack(z):
        g=[]
        for _ in range(m+1):
            b=((z+B//2)&(B-1))-B//2
            g.append(b)
            z=(z-b)>>bits
        assert z==0
        return tuple(g)
    g0=unpack(arr[(0,)*5])
    rows=[unpack(z) for z in arr.flat if z]
    aug.cache_clear()
    flats.cache_clear()
    kernel.cache_clear()
    return g0,rows

def value(g,k):
    if k>=0:
        v=g[-1]
        for b in reversed(g[:-1]):
            v=b-(v<<k)
        return v
    v=g[0]
    for b in g[1:]:
        v=b-(v<<(-k))
    return (-1)**(len(g)-1)*v

seps={15:(-13,-7,-4,-3,-1,1),16:(-14,-8,-5,-3,-2,0),
      17:(-15,-9,-5,-4,-2,-1,1),18:(-16,-9,-6,-4,-2,-1,0)}

def check_point(g0,rows,k,s):
    return s*value(g0,k)>0 and all(s*value(g,k)>=0 for g in rows)

for r in (18,17,16,15):
    p=1
    s=r-8*p
    start=monotonic()
    counts=[0,0]; nrows=0; misses=[]; unresolved=[]
    for a,b,c in combinations(range(s+3),3):
        u=(a,b-a-1,c-b-1,s+2-c)
        for i,d in enumerate((5,3)):
            if d==3 and (u[0]>u[1] or u[2]>u[3]):
                continue
            g0,rows=size_basis(p,d,u)
            assert min(g0[0],g0[-1])>0
            assert all(min(g[0],g[-1])>=0 for g in rows)
            counts[i]+=1
            nrows+=len(rows)
            m=(r-1)//2
            assert len(seps[r])==m-1
            if not all(check_point(g0,rows,k,(-1)**j) for j,k in enumerate(seps[r],1)):
                misses.append((d,u))
                alt=[]
                for k in range(-23,8):
                    if check_point(g0,rows,k,(-1)**(len(alt)+1)):
                        alt.append(k)
                        if len(alt)==m-1:
                            break
                if len(alt)<m-1:
                    unresolved.append((d,u,g0))
                    print("UNRESOLVED",r,d,u,g0,flush=True)
            if r==18 and d==5 and u==(1,2,3,4):
                print("EXAMPLE18","minimal n",(4,5,6,7,4),"G",g0,
                      "scaled evaluations",[value(g0,k) for k in seps[r]],flush=True)
    print("RANK",r,"intersect/disjoint",counts,"nonzero rows",nrows,
          "fixed-separator misses",len(misses),"unresolved",len(unresolved),
          "elapsed",round(monotonic()-start,1),flush=True)
```

