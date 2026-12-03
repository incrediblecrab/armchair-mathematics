```python
from math import comb, gcd
from functools import lru_cache
from collections import Counter
import numpy as np

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def hist(ws,t):
    if not ws:
        if not t: yield ()
        return
    w=ws[-1]
    for j in range(t//w+1):
        for v in hist(ws[:-1],t-j*w):
            yield v+(j,)

def profiles(n,m):
    out=[]
    for p in hist(tuple(range(1,n+1)),n):
        rem=C(n,2)-sum(C(k,2)*u for k,u in enumerate(p,1))
        for q in hist(tuple(C(k,2) for k in range(2,n+1)),rem):
            if sum(q)>=m:out.append(p+(0,)+q)
    return np.array(out,dtype=np.int64)

@lru_cache(None)
def draws(n,k,x):
    return tuple((j,C(k,j)*C(n-k,x-j)) for j in range(max(0,x+k-n),min(k,x)+1))

# The weighted test is the line-arrangement specialization of Langer's
# orbifold BMY inequality. With positive integer weights and total S,
# scale weights by 3/S. Eligibility: 3*w_i <= S and 3*s_L <= 2*S.
# Necessary: 3 sum_L [s_L^2 - max(0,2*max_L(w)-s_L)^2] >= 4*S^2.
# For unit weights this is the usual Langer incidence bound.
@lru_cache(None)
def coef(n,m,x,y,z,wr,wb,wp,mode):
    D=C(n,x)*C(m,y)
    def score(i,j,h):
        t=i+j+h
        if t<2:return 0
        if mode=='M':return 3-t
        if mode=='H':return 4 if t==2 else 3 if t==3 else -4*max(t-4,0)
        if mode=='S':return 2 if t==2 else 3 if t==3 else 15-4*t
        s=wr*i+wb*j+wp*h
        top=max(wr if i else 0,wb if j else 0,wp if h else 0)
        return 3*(s*s-max(0,2*top-s)**2)
    def line(k,l,h):
        return sum(u*v*score(i,j,h) for i,u in draws(n,k,x) for j,v in draws(m,l,y))
    o=line(1,1,0)
    w=tuple(line(k,0,z) for k in range(1,n+1))+tuple(line(k,1,0)-k*o for k in range(1,n+1))
    return np.array(w,dtype=np.int64),o

def stats(A):
    n=A.shape[1]//2
    k=np.arange(1,n+1)
    return A[:,n:]@k,((A[:,:n]>0)*k).max(axis=1),((A[:,n:]>0)*k).max(axis=1)

def run(a,b):
    A=profiles(a,b);B=A if a==b else profiles(b,a)
    u,pa,qa=stats(A);v,pb,qb=stats(B)
    ok=(u[:,None]+v<=a*b)&((pa[:,None]>1)|(pb>1))
    if a==b:ok=np.triu(ok)
    I,J=np.nonzero(ok)
    xa,xb,za,zb=pa,qa,pb,qb
    ct=Counter()
    def test(x,y,z,wr,wb,wp,mode):
        nonlocal I,J
        if not len(I):return
        n=x+y+z
        if mode in ('M','H','S'):
            lim={'M':n-1,'H':n-3,'S':n-4}[mode]
            if lim<2:return
            ea=(np.minimum(pa,x)+z<=lim)&(np.minimum(qa,x)+min(y,1)<=lim)
            eb=(np.minimum(pb,y)+z<=lim)&(np.minimum(qb,y)+min(x,1)<=lim)
            rhs={'M':3,'H':4*n,'S':16}[mode]
        else:
            S=x*wr+y*wb+z*wp
            if 3*max(wr if x else 0,wb if y else 0,wp if z else 0)>S:return
            lim=2*S//3
            ea=(wr*np.minimum(pa,x)+wp*z<=lim)&(wr*np.minimum(qa,x)+wb*min(y,1)<=lim)
            eb=(wb*np.minimum(pb,y)+wp*z<=lim)&(wb*np.minimum(qb,y)+wr*min(x,1)<=lim)
            rhs=4*S*S
        eligible=ea[I]&eb[J]
        if not eligible.any():return
        ra,o=coef(a,b,x,y,z,wr,wb,wp,mode)
        rb,oo=coef(b,a,y,x,z,wb,wr,wp,mode)
        assert o==oo
        bound=rhs*C(a,x)*C(b,y)-a*b*o
        keep=~eligible|((A@ra)[I]+(B@rb)[J]>=bound)
        if not keep.all():
            ct[mode,x,y,z,wr,wb,wp]+=int((~keep).sum())
            I,J=I[keep],J[keep]

    samples=sorted(((x,y,z) for x in range(a+1) for y in range(b+1) for z in range(2)
                    if x+y+z>=3),key=sum,reverse=True)
    for mode in ('M','H','S','L'):
        for x,y,z in samples:test(x,y,z,1,1,1,mode)
        print((a,b),mode,"integer profile pairs",len(I),flush=True)
    expected={(7,11):2068,(8,10):31586,(9,9):30858}
    orig=expected[a,b]
    assert sum(v for k,v in ct.items() if k[0] in ('S','L'))==orig-len(I)
    # S is Shnurnikov for n-point restrictions with no n,n-1,n-2,n-3
    # collinear: 2 t2+3 t3 >= 16+sum_{k>=4}(4k-15)t_k.
    for bound,samps in [(9,[(a,b,1),(a,b,0)]),(3,samples)]:
        cnt=0
        for x,y,z in samps:
            weights=sorted({(wr,wb,wp if z else 0)
                            for wr in range(1,bound+1) for wb in range(1,bound+1)
                            for wp in (range(1,bound+1) if z else (0,))
                            if gcd(gcd(wr,wb),wp)==1},key=lambda t:(sum(t),t))
            for wr,wb,wp in weights:
                if wr==wb==1 and wp==z:continue
                test(x,y,z,wr,wb,wp,'W')
                cnt+=1
        print((a,b),"weighted BMY",bound,"tests visited",cnt,"remaining",len(I),flush=True)
    by=Counter((max(int(pa[i]),int(pb[j])),max(int(qa[i]),int(qb[j]))) for i,j in zip(I,J))
    print("largest new cuts",sorted(((n,k) for k,n in ct.items() if k[0] not in ('M','H')),reverse=True)[:6],
          "remaining by largest p-group",sorted(Counter({k:sum(v for (u,_),v in by.items() if u==k)
                                                           for k,_ in by}).items()),flush=True)
    coef.cache_clear()

for a,b in [(7,11),(8,10),(9,9)]:run(a,b)
```
