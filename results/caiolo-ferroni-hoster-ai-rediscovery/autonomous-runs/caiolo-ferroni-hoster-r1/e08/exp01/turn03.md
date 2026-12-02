```python
from functools import cache
from itertools import product, combinations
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

def basis(p,d,u):
    F=profile(p,d,u)
    cap=tuple(F[1<<i] for i in range(5))
    r=F[-1]
    # A shifted coefficient is a mixed difference of order <=sum(cap).
    # At the stencil points, each gamma coefficient is <=2^r (2 sum(cap))^r
    # by the EL-chain formula: at most N^r maximal chains on N elements.
    bits=sum(cap)+r*(1+(2*sum(cap)).bit_length())+4
    B=1<<bits
    U=[1,1]
    for k in range(2,r+1):
        U.append(U[-1]-B*U[-2])
    stride=[prod(cap[:i]) for i in range(5)]
    boolean=[1]
    for h in range(1,r+1):
        boolean.append(-sum(comb(h,j)*(-1)**(h-j)*U[h-j]*boolean[j] for j in range(h)))
    @cache
    def kernel(h,a):
        return sum(comb(h,k)*boolean[h-k]*(-1)**(a+k)*U[a+k] for k in range(h+1))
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
                    w=(-1)**(a+1)*U[a-1] if final else -comb(h,j)*kernel(h-j,a)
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
        M=np.array([[comb(c,v-e) if v>=e else 0 for v in range(c)]
                    for e in range(c)],dtype=object)
        arr=np.moveaxis(np.tensordot(M,arr,axes=(1,i)),0,i)
    def unpack(z):
        g=[]
        for _ in range((r-1)//2+1):
            b=((z+B//2)%B)-B//2
            g.append(b)
            z=(z-b)>>bits
        assert z==0
        return tuple(g)
    rows={idx:unpack(arr[idx]) for idx in np.ndindex(*cap) if arr[idx]}
    aug.cache_clear()
    flats.cache_clear()
    kernel.cache_clear()
    return cap,rows

def at(rows,z):
    return tuple(sum(g[j]*prod(comb(b,a) for b,a in zip(z,e))
                     for e,g in rows.items() if all(a<=b for a,b in zip(e,z)))
                 for j in range(len(rows[(0,)*5])))

def H(r,g):
    return tuple(sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)
                     if j<=i<=r-1-j) for i in range(r))

def direct(p,d,u,n):
    F=profile(p,d,u)
    assert all(F[a]+F[b]>=F[a|b]+F[a&b] for a in range(32) for b in range(32))
    assert all(F[a]<=F[a|1<<i] for a in range(32) for i in range(5))
    outside=[[i for i in range(5) if not j>>i&1] for j in range(32)]
    flat=[]
    for s in product(*(range(ni+1) for ni in n)):
        costs=[b+sum(s[i] for i in I) for b,I in zip(F,outside)]
        h=min(costs)
        missing=sum(1<<i for i in range(5) if s[i]<n[i])
        if not any(j&missing and v==h for j,v in enumerate(costs)):
            flat.append((h,s))
    flat.sort(reverse=True)
    done=[]
    for h,s in flat:
        k=F[-1]-h
        v=[0]*k+[(-1)**k]
        group=[[0]*(k+1) for j in range(k+1)]
        for hh,t,q in done:
            if hh>h and all(a<=b for a,b in zip(s,t)):
                w=prod(comb(ni-a,b-a) for ni,a,b in zip(n,s,t))
                z=group[hh-h]
                for i,b in enumerate(q):
                    z[i]+=w*b
        for j in range(1,k+1):
            for i,b in enumerate(group[j]):
                if b:
                    for l in range(j+1):
                        v[i+l]-=(-1)**j*b
        if k:
            assert v.pop()==0
        done.append((h,s,v))
    return len(flat),tuple(done[-1][2])

def comps(s):
    for a,b,c in combinations(range(s+3),3):
        yield (a,b-a-1,c-b-1,s+2-c)

def horner(g,k):
    n=-(1<<max(k,0)); q=1<<max(-k,0)
    v=g[-1]; h=1
    for b in reversed(g[:-1]):
        h*=q
        v=v*n+b*h
    return v

def test(p,r,cases):
    start=monotonic()
    m=(r-1)//2
    candidates={k:None for k in range(-23,7)}
    count=0; nr=0
    for d,u in cases:
        cap,rows=basis(p,d,u)
        g0=rows[(0,)*5]
        assert min(g0[0],g0[-1])>0
        assert all(min(g[0],g[-1])>=0 for g in rows.values())
        for k,old in list(candidates.items()):
            v=horner(g0,k)
            sig=(v>0)-(v<0)
            if not sig or old not in (None,sig) or any(sig*horner(g,k)<0 for g in rows.values()):
                del candidates[k]
            else:
                candidates[k]=sig
        count+=1
        nr+=len(rows)
    sep=[]
    for k,z in candidates.items():
        if z==(-1)**(len(sep)+1) and len(sep)<m-1:
            sep.append(k)
    print("BATCH",p,r,"profiles",count,"rows",nr,"separator log2",sep,
          "complete",len(sep)==m-1,"sec",round(monotonic()-start,2),flush=True)

for d in (5,3):
    u=(1,0,0,0)
    cap,rows=basis(1,d,u)
    for z in [(0,)*5,(1,0,2,1,6)]:
        n=tuple(a+b for a,b in zip(cap,z))
        types,h=direct(1,d,u,n)
        g=at(rows,z)
        assert h==H(9,g)
        print("DIRECT",d,n,types,"G",g,"H",h,flush=True)

for p,r in [(1,k) for k in range(15,19)]+[(2,k) for k in range(16,19)]:
    s=r-8*p
    a,b=divmod(s,4)
    us=sorted({tuple(a+(i<b) for i in range(4)),(s,0,0,0),(0,0,s,0)})
    test(p,r,[(d,u) for d in (5,3) for u in us])
for p,r in [(2,k) for k in range(16,19)]+[(1,k) for k in range(8,15)]:
    test(p,r,[(d,u) for d in (5,3) for u in comps(r-8*p)
              if d==5 or (u[0]<=u[1] and u[2]<=u[3])])
```
