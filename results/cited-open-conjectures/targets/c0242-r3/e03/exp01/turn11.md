```python
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import primerange

# (dimension, last certified end-prime, first index of the integer
# terminal test not excluded by strict dominance in turn 10)
cases = [(8226,6907,3238),(8227,6907,3241),(8228,6899,3239),
         (8194,6907,3226),(8229,6899,3242),(8196,6907,3227),
         (8206,6907,3231),(8207,6899,3233),(8246,6899,3246)]

class Limit(Exception):
    pass

@lru_cache(maxsize=14)
def trits(m):
    q = np.arange(3**m,dtype=np.int32)
    a = np.empty((len(q),m),np.int8)
    for j in range(m):
        a[:,j] = q%3-1
        q //= 3
    return a

def join(R,cols,W,T,new,p):
    N,m = len(R),len(new)
    b = min(range(m+1),key=lambda j:3**j+N*3**(m-j))
    if max(3**b,N*3**(m-b))>2100000:
        raise Limit
    def sums(rows,indices):
        if not indices:
            return np.zeros((len(rows),2),np.int32)
        return rows @ np.array([W.get(i,(0,0)) for i in indices],np.int32)%p
    A,B = trits(m-b),trits(b)
    sa,sb = sums(A,new[:m-b]),sums(B,new[m-b:])
    keys=sb[:,0]*p+sb[:,1]; perm=np.argsort(keys); keys=keys[perm]
    target=(T-sums(R,cols))%p
    parts=[]; total=0; batch=max(1,60000//len(A))
    for st in range(0,N,batch):
        t=(target[st:st+batch,None,:]-sa[None,:,:])%p
        wanted=(t[:,:,0]*p+t[:,:,1]).ravel()
        lo=keys.searchsorted(wanted)
        ct=keys.searchsorted(wanted,"right")-lo
        ix=np.flatnonzero(ct); c=ct[ix]; num=int(c.sum())
        total+=num
        if total>85000: raise Limit
        if num:
            rep=np.repeat(ix,c)
            j=perm[np.repeat(lo[ix],c)+np.arange(num)-np.repeat(c.cumsum()-c,c)]
            parts.append(np.column_stack((R[st+rep//len(A)],A[rep%len(A)],B[j])))
    return np.concatenate(parts) if parts else np.empty((0,len(cols)+m),np.int8)

def solve(n,base,terminal,stop):
    H,C=n-base,3491
    L=(n+1)//2
    tags=[0]+([1] if n not in (8194,8246) else [])+([2] if n%2==0 else [])
    pr=list(map(int,primerange(n//3+1,n+1)))
    events=[(p,n%p,p if 2*p<=n else L) for p in pr]
    @lru_cache(maxsize=100)
    def event(p):
        r,h=divmod(n,p)
        b=np.ones(h+1,np.int32)
        for u in range(h):
            b[u+1]=-int(b[u])*(h-u)*pow(u+1,-1,p)%p
        k=np.arange(h+1,dtype=np.int32)
        if r==2:
            mid=np.arange(p,L,dtype=np.int32)
            k=np.concatenate((k,mid)); b=np.concatenate((b,-2*b[:len(mid)]))
        x=(2*k.astype(np.int64)-n)%p
        a=b.astype(np.int64)*pow(1,1,p)%p if n%2 else b.astype(np.int64)*x%p
        w=np.column_stack((a,a*x*x%p)).astype(np.int32)
        return k,w
    def pattern(tag,k):
        return 0*k if tag==0 else 0*k+1 if tag==1 else 1-2*(k%2)
    def size(ev,h,c):
        p,a,b=ev
        return max(0,min(a,c-1)-h)+max(0,c-max(b,h+1))
    def options(h,c):
        return sorted(((s,p,a,b) for p,a,b in events if (s:=size((p,a,b),h,c))),
                      key=lambda q:(q[0],n%q[1],-q[1]))
    steps=peak=0; last=[]; issues=[]
    while C>terminal and monotonic()<stop:
        front=options(H,C)
        good=False; issues=[]
        for m0,first,a0,b0 in front[:5]:
            if m0>26 or monotonic()>stop: break
            rows={t:np.empty((1,0),np.int8) for t in tags}
            col=[]; used=[]; h,c=H,C
            for depth in range(7):
                if monotonic()>stop:break
                if not depth:
                    opts=[(m0,first,a0,b0)]
                else:
                    free=[(0,p,a,b) for p,a,b in events if p not in used
                          and size((p,a,b),H,C) and not size((p,a,b),h,c)]
                    opts=free+options(h,c)
                applied=False
                for m,p,a,b in opts[:12]:
                    if m>26 or monotonic()>stop: break
                    k,w=event(p)
                    un=(k>H)&(k<C)
                    W=dict(zip(map(int,k[un]),map(tuple,w[un])))
                    new=sorted(W.keys()-set(col))
                    if len(new)!=m:continue
                    end=k<=H
                    proposed={}
                    try:
                        for tag,R in rows.items():
                            T=-(pattern(tag,k[end]).astype(np.int64)@w[end])%p
                            out=join(R,col,W,T,new,p)
                            if len(out): proposed[tag]=out
                    except Limit: continue
                    rows=proposed;col+=new;used.append(p);h=max(h,a);c=min(c,b)
                    assert 0 in rows
                    peak=max(peak,sum(map(len,rows.values())))
                    applied=True;break
                if not applied:break
                K=np.array(col,np.int32)
                ed=np.zeros(len(K),bool); cd=ed.copy()
                for tag,R in rows.items():
                    ed|=(R!=pattern(tag,K)).any(0);cd|=(R!=0).any(0)
                badE=set(map(int,K[ed])); badC=set(map(int,K[cd]))
                hh,cc=H,C
                while hh<min(h,C-1) and hh+1 not in badE:hh+=1
                while cc>max(c,H+1) and cc-1 not in badC:cc-=1
                if hh!=H or cc!=C or len(rows)<len(tags):
                    H,C,tags=hh,cc,list(rows);steps+=1;good=True;last=used[:]
                    break
            if good:break
            issues.append((first,m0,used))
        if not good:break
    print(n,"end through",H,"center zero from",C,"terminal",terminal,
          "D!=0 exhausted",C<=terminal,"steps",steps,"peak ternary rows",peak,
          "last",last,"next",[(s,p,a,b) for s,p,a,b in options(H,C)[:5]],
          "unfinished batches",issues,"clock",monotonic()>=stop,flush=True)

deadline=monotonic()+272
for n,base,t in cases:
    if monotonic()>=deadline:break
    solve(n,base,t,min(deadline,monotonic()+29))
```
