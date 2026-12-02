```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="fiveblock_"))
src = r'''
from functools import cache
from itertools import product
from math import comb, prod
import numpy as np

def profile(p,d,u):
    def V(j,e):
        return (0,2,3+(j==e),4,4)[j.bit_count()]
    m = [sum(u[i] for i in range(4) if j>>i&1) for j in range(16)]
    return ([p*(V(j,12)+j.bit_count())+m[j] for j in range(16)] +
            [p*(4+V(j,d))+m[j] for j in range(16)])

def size_basis(p,d,u):
    F = profile(p,d,u)
    cap = [F[1<<i] for i in range(5)]
    r = F[31]
    # At n=2*cap every shifted binomial basis weight is >=1.
    # Absolute gamma-chain weight <=2^r, and there are <=2^r*(2*sum(cap))^r chains.
    bits = (8*sum(cap)).bit_length()*r+3
    B = 1<<bits
    U = [1,1]
    for k in range(2,r+1):
        U.append(U[-1]-B*U[-2])
    stride = [prod(cap[:i]) for i in range(5)]
    def subsets(K):
        L = K
        while L:
            L = (L-1)&K
            yield L

    @cache
    def flats(K,L):
        C = K^L
        I = [i for i in range(5) if C>>i&1]
        bounds = [F[L|1<<i]-F[L] for i in I]
        if min(bounds)<=0:
            return {}
        tests = [(tuple(a for a,i in enumerate(I) if J>>i&1),F[L|J]-F[L])
                 for J in [C,*subsets(C)] if J.bit_count()>=2]
        out = {}
        for v in product(*(range(k) for k in bounds)):
            if all(sum(v[a] for a in W)<b for W,b in tests):
                key = sum(stride[i]*z for i,z in zip(I,v))
                out.setdefault(sum(v),[]).append(key)
        return out

    # A^{-1} on the Boolean summand, with A(gap)=(-1)^gap U_gap
    # after normalizing by (1+x)^gap.
    augB = [1]
    for k in range(1,r+1):
        augB.append(-sum(comb(k,j)*(-1)**(k-j)*U[k-j]*augB[j] for j in range(k)))
    @cache
    def kernel(h,a):
        return sum(comb(h,k)*augB[h-k]*(-1)**(a+k)*U[a+k] for k in range(h+1))
    @cache
    def aug(K,h):
        if not K:
            return {0:augB[h]}
        return calc(K,h,False)
    def calc(K,h,final):
        out = {}
        for L in subsets(K):
            for s, offsets in flats(K,L).items():
                a = F[K]-F[L]-s
                assert a>0
                temp = {}
                for j in range(h+1):
                    w = ((-1)**(a+1)*U[a-1] if final else -comb(h,j)*kernel(h-j,a))
                    if w:
                        for k,b in aug(L,s+j).items():
                            temp[k] = temp.get(k,0)+w*b
                for off in offsets:
                    for k,b in temp.items():
                        key = k+off
                        out[key] = out.get(key,0)+b
        return out
    raw = calc(31,0,True)
    arr = np.zeros(cap,dtype=object,order='F')
    vec = arr.ravel(order='F')
    for k,b in raw.items():
        vec[k]=b
    # binom(n,v) = sum_e binom(cap,v-e) binom(n-cap,e)
    for i,c in enumerate(cap):
        M = np.array([[comb(c,v-e) if v>=e else 0 for v in range(c)]
                      for e in range(c)],dtype=object)
        arr = np.moveaxis(np.tensordot(M,arr,axes=(1,i)),0,i)
    m = (r-1)//2
    def unpack(z):
        row = []
        for j in range(m+1):
            b = ((z+B//2)%B)-B//2
            row.append(b)
            z = (z-b)>>bits
        assert z==0
        return tuple(row)
    result = {idx:unpack(arr[idx]) for idx in np.ndindex(*cap) if arr[idx]!=0}
    aug.cache_clear()
    return r,cap,result

def horner(g,n,q):
    # q^deg G(n/q)
    v=g[-1]; h=1
    for a in reversed(g[:-1]):
        h*=q
        v=v*n+a*h
    return v

def Hcoef(r,g):
    return tuple(sum(b*comb(r-1-2*j,i-j) for j,b in enumerate(g)
                     if j<=i<=r-1-j) for i in range(r))

def signgrid(rows,grid):
    g0=rows[(0,)*5]
    out=[]
    for a,q in grid:
        sign=0
        v=horner(g0,-a,q)
        if v:
            s=1 if v>0 else -1
            if all(s*horner(g,-a,q)>=0 for g in rows.values()):
                sign=s
        out.append(sign)
    return out

def separators(signs,grid,m):
    want=-1; chosen=[]
    for s,point in zip(signs,grid):
        if len(chosen)<m-1 and s==want:
            chosen.append(point)
            want=-want
    return chosen

def at_sizes(rows,extra):
    ans=[0]*len(next(iter(rows.values())))
    for e,g in rows.items():
        if all(a<=b for a,b in zip(e,extra)):
            w=prod(comb(b,a) for a,b in zip(e,extra))
            for j,b in enumerate(g):
                ans[j]+=w*b
    return tuple(ans)

grid=[(2**max(k,0),2**max(-k,0)) for k in range(-19,6)]
'''
path=work/"five.py"
path.write_text(src)
exec(compile(src,str(path),"exec"))
from time import monotonic
print("MODULE",path,flush=True)
common=[True]*len(grid)
for d in (5,3):
    for i in range(4):
        u=tuple(int(i==j) for j in range(4))
        start=monotonic()
        r,cap,rows=size_basis(1,d,u)
        sig=signgrid(rows,grid)
        assert all(g[0]>=0 and g[-1]>=0 for g in rows.values())
        assert rows[(0,)*5][0]>0 and rows[(0,)*5][-1]>0
        common=[s if old is True or s==old else 0 for old,s in zip(common,sig)]
        sep=separators(sig,grid,4)
        print("d,u,terms,sep,sec",d,u,len(rows),sep,round(monotonic()-start,3),flush=True)
        if i==0:
            for z in [(0,)*5,(0,0,0,0,37)]:
                g=at_sizes(rows,z)
                print("n",tuple(a+b for a,b in zip(cap,z)),"G",g,"H",Hcoef(r,g))
print("common",[(pt,s) for pt,s in zip(grid,common) if s])
```
