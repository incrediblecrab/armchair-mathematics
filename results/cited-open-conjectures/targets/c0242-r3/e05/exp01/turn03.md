```python
from math import comb
from collections import defaultdict, Counter
import numpy as np
from sympy import primerange

def key(z,p):
    return ((z[:,0]*p+z[:,1])*p+z[:,2])*p+z[:,3]

def subsets(A,p):
    z=np.zeros((1<<len(A),4),dtype=np.int64)
    for i,c in enumerate(A):
        z[1<<i:2<<i]=(z[:1<<i]+c)%p
    return z

def hit(keys,wanted):
    order=np.argsort(keys)
    sk=keys[order]
    lo=sk.searchsorted(wanted)
    cnt=sk.searchsorted(wanted,side="right")-lo
    i=np.repeat(np.arange(len(lo)),cnt)
    return i,order[lo[i]+np.arange(len(i))-np.repeat(np.cumsum(cnt)-cnt,cnt)]

def oldsum(A,m,p):
    z=np.zeros((len(m),4),dtype=np.int64)
    for s in range(0,len(A),8):
        tab=subsets(A[s:s+8],p)
        z+=tab[(m>>s)&(len(tab)-1)]
    return z

def seed(n):
    w=0
    for p in reversed(list(primerange(8209,n-2))):
        h=n-p
        b0=[(-1)**i*comb(h-3,i)%p for i in range(h-2)]
        base=np.array([[b0[k-t] if 0<=k-t<=h-3 else 0 for t in range(4)]
                       for k in range(h+1)],dtype=np.int64)
        a,b=-base,base[::-1]
        g=h+1-w
        if not w:
            L,R=hit(key(subsets(b,p),p),key((-subsets(a[1:],p))%p,p))
            L=2*L
        else:
            old=oldsum(a[:w],L,p)+oldsum(b[:w],R,p)
            x,y=subsets(a[w:],p),subsets(b[w:],p)
            if g<=7:
                table=(x[:,None,:]+y[None,:,:]).reshape(-1,4)%p
                i,j=hit(key(table,p),key((-old)%p,p))
                L,R=L[i]+((j>>g)<<w),R[i]+((j&((1<<g)-1))<<w)
            else:
                pairs=[]
                for l,r,z in zip(L,R,old):
                    s,t=hit(key(y,p),key((-x-z)%p,p))
                    pairs.extend(zip(l+(s<<w),r+(t<<w)))
                L,R=map(np.array,zip(*pairs))
        w=h+1
    def rev(x):
        return int(format(int(x),"0%db"%w)[::-1],2)<<(n+1-w)
    mask=(1<<w)-1
    return mask|rev(mask),[int(l)|rev(r) for l,r in zip(L,R)],list(zip(map(int,L),map(int,R)))

def rows(n,p,a):
    N=max(a*p,n-3)
    v=defaultdict(lambda:[0]*4)
    if N>n: return {}
    r=N-a*p
    b=[(-1)**(r-i)*comb(r,i) for i in range(r+1)]
    for j in range(a+1):
        c=(-1)**(a-j)*comb(a,j)
        for t in range(n-N+1):
            for i,x in enumerate(b):
                v[t+j*p+i][t]+=c*x
    return {k:tuple(x%p for x in z) for k,z in v.items() if any(x%p for x in z)}

def dyad(n,m):
    v=defaultdict(lambda:[0]*4)
    s=n-8195
    for j in range(0,8193,8192//(m//2)):
        c=comb(8192,j)%m
        for t in range(4):
            for i in range(s+1):
                v[t+j+i][t]+=c*(-1)**(s-i)*comb(s,i)
    return {k:tuple(x%m for x in z) for k,z in v.items() if any(x%m for x in z)}

def join(mask,states,rows,p,limit=36,cap=3000):
    free=sorted(k for k in rows if not (mask>>k)&1)
    if len(free)>limit: return None
    known=[k for k in rows if (mask>>k)&1]
    groups=defaultdict(list)
    for z in states:
        v=[0]*4
        for k in known:
            if (z>>k)&1:
                for t in range(4): v[t]-=rows[k][t]
        groups[tuple(x%p for x in v)].append(z)
    a=len(free)//2
    segs=[free[:a],free[a:]]
    X,Y=[subsets([rows[k] for k in seg],p) for seg in segs]
    order=np.argsort(key(Y,p))
    sk=key(Y,p)[order]
    def scatter(x,ks):
        return sum(1<<k for j,k in enumerate(ks) if (x>>j)&1)
    out=[]
    for target,zs in groups.items():
        w=key((np.array(target)-X)%p,p)
        lo=sk.searchsorted(w)
        cnt=sk.searchsorted(w,side="right")-lo
        if len(out)+int(cnt.sum())*len(zs)>cap: return None
        i=np.repeat(np.arange(len(lo)),cnt)
        j=order[lo[i]+np.arange(len(i))-np.repeat(np.cumsum(cnt)-cnt,cnt)]
        for x,y in zip(i,j):
            extra=scatter(int(x),segs[0])|scatter(int(y),segs[1])
            out.extend(z|extra for z in zs)
    assert 0 in out
    return mask|sum(1<<k for k in free),out

def mid(n,mask,z):
    k=n//2
    b=(z>>k)&1
    while k>=0 and all(((mask>>i)&1) and ((z>>i)&1)==b for i in (k,n-k)):
        k-=1
    return k+1,b

for n in range(8256,8262):
    mask,ss,lr=seed(n)
    print("seed",n,lr,flush=True)
    ops=[(8191,1),(8179,1),(8171,1),(8167,1),(8161,1),(8147,1),
         (4129,2),(4127,2),(2753,3),(2749,3),(2063,4),
         (4111,2),(4099,2),(4093,2),(4091,2),(4,0),(8,0)]
    for p,a in ops:
        v=rows(n,p,a) if a else dyad(n,p)
        if not v: continue
        free=sorted(k for k in v if not ((mask>>k)&1))
        res=join(mask,ss,v,p)
        if res is not None: mask,ss=res
        print(n,p,"fresh",len(free),"joined",len(ss) if res is not None else "-",
              "mid",dict(Counter(mid(n,mask,z) for z in ss)) if res is not None else "",
              flush=True)
```
