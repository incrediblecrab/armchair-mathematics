```python
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import primerange

NS = (8226,8227,8228,8194,8229,8196,8206,8207,8246)
deadline = monotonic()+274

# Independently close D=0 with the other two moments. By complementation
# normalize F(floor(n/2))=0; by reflection the other central value is zero too.
def symmetric_weights(n):
    m=n//2; j=n%2; b=1; W=[]; V=[]; T=m
    P=[[0],[0]]; Q=[[0],[0]]
    for t in range(m):
        x=n-2*t
        w=b*x**j; v=w*x*x
        W.append(w); V.append(v)
        if T==m:
            parity=t%2; opp=1-parity
            for a in range(1,13):
                c=(x+2*a)**2; s=max(0,t-a+1)
                # Largest possible cancellation of the t term in c*M_j-M_(j+2)
                # by earlier Boolean entries, retaining their prescribed signs.
                cancel=(Q[parity][s]-c*P[parity][s]
                        +c*(P[opp][t]-P[opp][s])-(Q[opp][t]-Q[opp][s]))
                assert cancel>=0
                if c*w-v>cancel: break
            else:
                T=t
        for e in (0,1):
            P[e].append(P[e][-1]+(w if e==t%2 else 0))
            Q[e].append(Q[e][-1]+(v if e==t%2 else 0))
        b=b*(n-t)//(t+1)
    return W,V,T

class Limit(Exception):
    pass

def table(w,p):
    x=y=np.zeros(1,np.int32)
    for a,b in w:
        x=np.concatenate((x,(x+a)%p))
        y=np.concatenate((y,(y+b)%p))
    return x,y

def extend(P,idx,W,newmask,p):
    I=idx[newmask]; m=len(I); N=len(P)
    old=~newmask
    # int64 accumulation, since some stages have thousands of coefficients.
    T=(-(P[:,idx[old]]@W[old].astype(np.int64)))%p
    if not m:
        return P[(T==0).all(1)]
    b=min(range(m+1),key=lambda j:(1<<j)+N*(1<<(m-j)))
    if max(1<<b,N*(1<<(m-b)))>2400000:
        raise Limit("join size")
    g=m-b; w=W[newmask]
    x,y=table(w[:g],p); a,d=table(w[g:],p)
    key=a*p+d; order=np.argsort(key); key=key[order]
    parts=[]; total=0; batch=max(1,50000//len(x))
    for st in range(0,N,batch):
        want=(((T[st:st+batch,0,None]-x)%p)*p+
              (T[st:st+batch,1,None]-y)%p).ravel()
        lo=key.searchsorted(want); ct=key.searchsorted(want,'right')-lo
        ix=np.flatnonzero(ct); c=ct[ix]; num=int(c.sum())
        total+=num
        if total>6000: raise Limit("Boolean row count")
        if not num: continue
        ii=np.repeat(ix,c)
        jj=order[np.repeat(lo[ix],c)+np.arange(num)-np.repeat(c.cumsum()-c,c)]
        rows=P[st+ii//len(x)].copy()
        for start,end,codes in [(0,g,ii%len(x)),(g,m,jj)]:
            for i in range(start,end):
                rows[:,I[i]]=codes&1; codes//=2
        parts.append(rows)
    assert total>=1
    return np.concatenate(parts)

def solve(n,stop):
    w,v,T=symmetric_weights(n)
    L=n//2; H=-1; C=L
    P=np.zeros((1,L),np.int8)
    todo=set(map(int,primerange(n//3+1,n+1)))
    stats=[0,0]; peak=1; work=0
    @lru_cache(maxsize=32)
    def event(p):
        r,h=divmod(n,p)
        I=list(range(min(L,h+1)))
        if r==2: I+=list(range(p,L))
        # The coefficients used for every join are computed directly from
        # the original integer binomial weights, not from a guessed template.
        W=np.array([((1-2*(k%2))*w[k]%p,(1-2*(k%2))*v[k]%p) for k in I],np.int32)
        return np.asarray(I,np.int32),W
    def size(p):
        r,h=divmod(n,p)
        return max(0,min(h,C-1)-H)+(max(0,C-max(H+1,p)) if r==2 else 0)
    while todo and monotonic()<stop:
        if C<=T and not P[:,T:].any():
            print("D=0 EXHAUSTED",n,"first unproved largest index T=",T,
                  "end",H,"assigned center from",C,"joined Boolean rows",len(P),
                  "events (end,center)",stats,"peak rows",peak,
                  "largest join width",work,
                  "normalized full solutions: only constant zero",flush=True)
            return
        reasons=[]
        for p in sorted(todo,key=lambda p:(size(p),n%p,-p)):
            m=size(p)
            if m>40 or monotonic()>stop: break
            idx,W=event(p)
            new=(idx>H)&(idx<C)
            assert m==int(new.sum())
            try:
                R=extend(P,idx,W,new,p)
            except Limit as e:
                reasons.append((p,m,str(e)))
                continue
            assert np.any(~R.any(1))
            r,h=divmod(n,p)
            P=R;H=max(H,min(h,L-1))
            if r==2:C=min(C,p)
            todo.remove(p);stats[r-1]+=1;work=max(work,m);peak=max(peak,len(R))
            break
        else:
            break
        if p in todo: break
    print("INCOMPLETE D=0",n,"T",T,"end",H,"center",C,"rows",len(P),
          "events",stats,"next",[(p,size(p)) for p in sorted(todo,key=size)[:4]],
          "limited",reasons[:4],"clock",monotonic()>=stop,flush=True)

for n in NS:
    if monotonic()>deadline: break
    solve(n,min(deadline,monotonic()+29))
```
