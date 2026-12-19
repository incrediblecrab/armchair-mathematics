```python
from time import monotonic
from functools import lru_cache
import numpy as np
from sympy import primerange

NS = (8226,8227,8228,8194,8229,8196,8206,8207,8246)
class Limit(Exception): pass

@lru_cache(maxsize=12)
def trits(m):
    code=np.arange(3**m,dtype=np.int32)
    X=np.empty((len(code),m),np.int8)
    for i in range(m):
        X[:,i]=code%3-1
        code//=3
    return X

def extend(R,old,W,p,T,new):
    N,m=len(R),len(new)
    b=min(range(m+1),key=lambda j: 3**j+N*3**(m-j))
    if max(3**b,N*3**(m-b))>1900000: raise Limit
    def sums(M,K):
        if not K: return np.zeros((len(M),2),np.int32)
        return M@np.array([W.get(i,(0,0)) for i in K],np.int32)%p
    A,B=trits(m-b),trits(b)
    sa=sums(A,new[:m-b]); sb=sums(B,new[m-b:])
    keys=sb[:,0]*p+sb[:,1]; perm=np.argsort(keys); keys=keys[perm]
    target=(T-sums(R,old))%p
    parts=[]; total=0
    batch=max(1,50000//len(A))
    for st in range(0,N,batch):
        t=(target[st:st+batch,None,:]-sa[None,:,:])%p
        want=(t[:,:,0]*p+t[:,:,1]).ravel()
        lo=keys.searchsorted(want); ct=keys.searchsorted(want,"right")-lo
        ix=np.flatnonzero(ct); c=ct[ix]; num=int(c.sum())
        total+=num
        if total>65000: raise Limit
        if not num: continue
        ii=np.repeat(ix,c)
        jj=perm[np.repeat(lo[ix],c)+np.arange(num)-np.repeat(c.cumsum()-c,c)]
        parts.append(np.column_stack((R[st+ii//len(A)],A[ii%len(A)],B[jj])))
    return np.concatenate(parts) if parts else np.empty((0,len(old)+m),np.int8)

def solve(n,stop):
    H,C=n-7669,3907
    L=(n+1)//2
    pr=list(map(int,primerange(n//3+1,n+1)))
    tags=[0]+([1] if n not in (8194,8246) else [])+([2] if n%2==0 else [])
    @lru_cache(maxsize=96)
    def event(p):
        r,h=divmod(n,p)
        b=np.ones(h+1,np.int32)
        for u in range(h):
            b[u+1]=(-int(b[u])*(h-u)*pow(u+1,-1,p))%p
        k=np.arange(h+1,dtype=np.int32)
        if r==2:
            mid=np.arange(p,L,dtype=np.int32)
            b=np.concatenate((b,-2*b[:len(mid)]))
            k=np.concatenate((k,mid))
        x=(2*k.astype(np.int64)-n)%p
        a=b.astype(np.int64)*(1 if n%2 else x)%p
        w=np.column_stack((a,a*x*x%p)).astype(np.int32)
        return k,w
    def extents(p):
        r,h=divmod(n,p)
        return h,p if r==2 else L
    def nextset(h,c):
        opts=[]
        for p in pr:
            a,b=extents(p)
            m=max(0,min(a+1,c)-h-1)+max(0,c-max(b,h+1))
            if m: opts.append((m,p))
        return sorted(opts,key=lambda z:(z[0],n%z[1],-z[1]))
    def pattern(tag,k):
        return 0*k if tag==0 else 0*k+1 if tag==1 else 1-2*(k%2)
    it=peak=0; last=[]
    while H+1<C and monotonic()<stop:
        # Keep *all* assignments of a small local batch until the next prime(s)
        # remove temporary deviations; project only coordinates fixed in every row.
        frontier=nextset(H,C)
        good=False; reasons=[]
        for m0,first in frontier[:4]:
            if m0>26 or monotonic()>stop: break
            rows={t:np.empty((1,0),np.int8) for t in tags}
            col=[]; used=[]; h,c=H,C
            for depth in range(5):
                if monotonic()>stop:break
                opts=[(m0,first)] if depth==0 else nextset(h,c)
                # A prime fully covered by the proposed batch is a free extra filter.
                if depth:
                    covered=[]
                    for p in pr:
                        if p in used: continue
                        a,b=extents(p)
                        orig=max(0,min(a+1,C)-H-1)+max(0,C-max(b,H+1))
                        if orig and a<=h and b>=c: covered.append((0,p))
                    opts=covered+opts
                applied=False
                for m,p in opts[:10]:
                    if m>26 or monotonic()>stop:break
                    k,w=event(p)
                    un=(k>H)&(k<C)
                    W=dict(zip(map(int,k[un]),map(tuple,w[un])))
                    new=sorted(W.keys()-set(col))
                    if len(new)!=m: continue
                    proposed={}
                    try:
                        for tag,R in rows.items():
                            end=k<=H
                            T=-(pattern(tag,k[end]).astype(np.int64)@w[end])%p
                            out=extend(R,col,W,p,T,new)
                            if len(out): proposed[tag]=out
                    except Limit: continue
                    rows=proposed; col+=new; used.append(p)
                    a,b=extents(p); h,c=max(a,h),min(b,c)
                    peak=max(peak,sum(map(len,rows.values())))
                    applied=True;break
                if not applied:break
                assert 0 in rows
                if h+1>=c:
                    K=np.array(col,np.int32)
                    assert set(K)==set(range(H+1,C))
                    nz=sum(len(R) if t else np.count_nonzero(R.any(1)) for t,R in rows.items())
                    if not nz:
                        print("ALL D!=0 EXHAUSTED",n,"last batch",used,"peak",peak,flush=True)
                        return
                K=np.array(col,np.int32)
                # In the overlapping case project the extensions of the *old*
                # end template and central zeros separately, not by an arbitrary cut.
                ed=np.zeros(len(K),bool); cd=ed.copy()
                for tag,R in rows.items():
                    ed|=(R!=pattern(tag,K)).any(0); cd|=(R!=0).any(0)
                badE=set(map(int,K[ed])); badC=set(map(int,K[cd]))
                hh,cc=H,C
                while hh<min(h,C-1) and hh+1 not in badE:hh+=1
                while cc>max(c,H+1) and cc-1 not in badC:cc-=1
                if hh!=H or cc!=C or len(rows)<len(tags):
                    H,C,tags=hh,cc,list(rows);it+=1;good=True;last=used[:]
                    break
            if good:break
            reasons.append((first,m0,used,sum(map(len,rows.values()))))
        if not good:break
    print(n,"end template through",H,"central zeros from",C,"template types",tags,
          "steps",it,"peak local ternary rows",peak,"last primes",last,
          "next",nextset(H,C)[:4],"obstructions",reasons if H+1<C else [],
          "clock",monotonic()>=stop,flush=True)

deadline=monotonic()+270
for n in NS:
    if monotonic()>=deadline:break
    solve(n,min(deadline,monotonic()+28))
```
