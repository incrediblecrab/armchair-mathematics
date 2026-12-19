```python
from math import comb
from bisect import bisect_right
from functools import lru_cache
import numpy as np
from sympy import primerange

ns = (8194,8196,8206,8207,8226,8227,8228,8229,8246)
pr = list(map(int,primerange(3,max(ns)+1)))
def rank(n):
    p = pr[bisect_right(pr,n//2)-1]
    q = pr[bisect_right(pr,n)-1]
    h = n-2*p
    return max(h,n-q)+1+(h+1)//2, n

@lru_cache(maxsize=12)
def digits(rad,m):
    x = np.arange(rad**m,dtype=np.int32)
    a = np.empty((len(x),m),dtype=np.int8)
    for i in range(m):
        z = x%rad
        a[:,i] = z-1 if rad==3 else 2*z-1
        x //= rad
    return a

def weights(n,p,sym):
    r,h = divmod(n,p)
    j = n%2 if sym else 1-n%2
    W = {}
    for i in range(r+1):
        for u in range(h+1):
            k = i*p+u
            if 2*k>n or (2*k==n and not sym):
                continue
            x = 2*u-h
            a = (-1)**(i+u)*comb(r,i)*comb(h,u)*pow(x,j,p)
            if sym and 2*k<n:
                a *= 2
            W[k]=(a%p,a*x*x%p)
    return W

def advance(cols,R,W,p,rad,side=900000,cap=30000):
    new=sorted(W.keys()-set(cols))
    m=len(new)
    b=min(range(m+1),key=lambda t:rad**t+len(R)*rad**(m-t))
    if max(rad**b,len(R)*rad**(m-b))>side:
        return None
    aa,bb=new[:m-b],new[m-b:]
    A,B=digits(rad,len(aa)),digits(rad,len(bb))
    def sums(arr,cs):
        if not cs:
            return np.zeros((len(arr),2),dtype=np.int32)
        return (arr@np.array([W.get(k,(0,0)) for k in cs],dtype=np.int32))%p
    sa,sb,old=sums(A,aa),sums(B,bb),sums(R,cols)
    key=sb[:,0]*p+sb[:,1]
    perm=np.argsort(key); key=key[perm]
    pieces=[]; total=0
    batch=max(1,32768//len(A))
    for st in range(0,len(R),batch):
        t=(-old[st:st+batch,None,:]-sa[None,:,:])%p
        want=(t[:,:,0]*p+t[:,:,1]).ravel()
        lo=key.searchsorted(want)
        ct=key.searchsorted(want,side='right')-lo
        total+=int(ct.sum())
        if total>cap:
            return None
        idx=np.flatnonzero(ct)
        if len(idx):
            c=ct[idx]; rep=np.repeat(idx,c)
            off=np.arange(int(c.sum()))-np.repeat(c.cumsum()-c,c)
            pieces.append(np.column_stack((R[st+rep//len(A)],A[rep%len(A)],B[perm[lo[rep]+off]])))
    return cols+aa+bb,(np.concatenate(pieces) if pieces else np.empty((0,len(cols)+m),np.int8))

for _,n in sorted(map(rank,ns)):
    qs=[p for p in pr if n//3<p<=n and n%p<=100]
    dw={p:weights(n,p,False) for p in qs}
    sw={p:weights(n,p,True) for p in qs}
    dc=[]; dr=np.empty((1,0),np.int8); seq=[]; best=None
    while True:
        rem=sorted(set(qs)-set(seq),key=lambda p:(len(dw[p].keys()-set(dc)),n%p,-p))
        hit=False
        for p in rem:
            ans=advance(dc,dr,dw[p],p,3)
            if ans is None:
                continue
            dc,dr=ans; seq.append(p); hit=True
            assert len(dr)>0
            if min(seq)<=n//2 and len(dr)<=65:
                best=(dc,dr,seq[:])
            break
        if not hit:
            break
    if best is None:
        print(n,"no compact two-sided stage",flush=True); continue
    dc,dr,seq=best
    h=max(n%p for p in seq)
    c=min(p for p in seq if p<=n//2)
    assert set(dc)==set(range(h+1))|set(range(c,(n+1)//2))
    universe=sorted(set(dc)|({n//2} if n%2==0 else set()))
    groups={}
    for d in dr:
        mask=tuple(k for k,v in zip(dc,d) if v)
        groups.setdefault(mask,[]).append(d)
    cnt=bad=missing=0
    shapes=set(); exceptions=[]
    for mask,ds in groups.items():
        fixed=set(mask)
        sc=[]; sr=np.empty((1,0),np.int8)
        todo=set(seq)
        while todo and len(sr):
            rem=sorted(todo,key=lambda p:(len(sw[p].keys()-fixed-set(sc)),n%p,-p))
            for p in rem:
                W={k:a for k,a in sw[p].items() if k not in fixed}
                ans=advance(sc,sr,W,p,2,side=1000000,cap=60000)
                if ans is not None:
                    sc,sr=ans;todo.remove(p);break
            else:
                missing+=len(ds);break
        if todo or not len(sr):
            continue
        assert set(sc)|fixed==set(universe)
        for d in ds:
            D=dict(zip(dc,map(int,d)))
            for s in sr:
                S=dict(zip(sc,map(int,s)))
                def pair(k):
                    a,b=D.get(k,0),S.get(k,0)
                    assert abs(a)+abs(b)==1
                    return ((1+b+a)//2,(1+b-a)//2)
                end=[pair(k) for k in range(h+1)]
                mid=[pair(k) for k in range(c,n//2+1)]
                cnt+=1
                if end[2:]==end[:-2] and mid[2:]==mid[:-2]:
                    shapes.add((tuple(end[:2]),tuple(mid[:2])))
                else:
                    bad+=1
                    if len(exceptions)<2:
                        exceptions.append((end[:6],mid[:6]))
    print(n,"end=0..",h,"center=",c,"..",n//2,"primes=",seq,
          "Drows=",len(dr),"masks=",len(groups),"fully joined Boolean rows=",cnt,
          "period<=2 on both blocks=",cnt-bad,"irregular=",bad,
          "uncompleted Drows=",missing,flush=True)
    if bad: print("irregular samples (initial pairs)",exceptions,flush=True)
    if not bad and not missing:
        print("shapes (left/reflected pairs in increasing half-index order):",sorted(shapes),flush=True)
```
