```python
from math import comb, isqrt
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

ns = [8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
      8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
      8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]
P = [p for p in range(2,max(ns)+1) if all(p%d for d in range(2,isqrt(p)+1))]
U=np.uint64
G=U(0x8000800080008000)
L=0x0001000100010001
def pack(ws):
    return U(sum(w<<(16*j) for j,w in enumerate(ws)))
def half(groups,p,sign):
    bias=G-U(L*p)
    a=np.zeros(1,dtype=U)
    for choices in groups:
        parts=[a]
        assert choices[0]==(0,0,0,0)
        for c in choices[1:]:
            z=a+pack(tuple((sign*w)%p for w in c))
            parts.append(z-(((z+bias)&G)>>U(15))*U(p))
        a=np.concatenate(parts)
    return a
def compatible(a,b):
    # Return every compatible left assignment. This does not depend on
    # which assignment is chosen as representative of a repeated key.
    order=np.argsort(b,kind="stable")
    k=np.append(b[order],U(2**64-1))
    i=np.searchsorted(k,a)
    ok=np.flatnonzero(k[i]==a)
    return ok,order[i[ok]]

@lru_cache(maxsize=1024)
def scalar(p,W):
    m=len(W)
    if m<2 or m>=p+1: return ()
    assert sum(W)%p==0
    mask=(1<<p)-1
    def add(s,w):return s|((s<<w)&mask)|(s>>(p-w))
    s,blocks=1,0
    for w in W:
        s=add(s,w)
        if s==mask:
            blocks+=1
            if blocks==3:return ()
            s=1
    memo,out={},[]
    for i,a in enumerate(W):
        for j in range(i+1,m):
            key=tuple(sorted((a,W[j])))
            if key not in memo:
                target,s=1<<(-a%p),1
                for l,w in enumerate(W):
                    if l!=i and l!=j:
                        s=add(s,w)
                        if s&target:break
                memo[key]=not(s&target)
            if memo[key]:out.append((i,j))
    return tuple(out)

@lru_cache(maxsize=1024)
def lucas(n,p):
    z=[(0,1)];place=1
    while n:
        n,d=divmod(n,p)
        ws=[comb(d,i)*(-1)**i%p for i in range(d+1)]
        z=[(k+i*place,w*b%p) for k,w in z for i,b in enumerate(ws)]
        place*=p
    return z
def size(n,p):
    m=1
    while n:
        n,d=divmod(n,p);m*=d+1
    return m

# Each residue u contributes one scalar T_u. Join possible values, not
# patterns of bits. Allow independent copies of a class across groups:
# this relaxation can miss deductions but can never create a false union.
def project_groups(n,p,root,merge,cap):
    r,h=divmod(n,p)
    if r>15 or h>128:return
    groups=[]
    for u in range(h+1):
        cw=Counter()
        for b,w in lucas(r,p):
            v=root(p*b+u)
            if v: cw[v]+=w
        pairs=[(v,w%p) for v,w in cw.items() if w%p]
        if not pairs: continue
        if len(pairs)>12:return
        vals=[0]
        for v,w in pairs: vals += [(x+w)%p for x in vals]
        dom=sorted(set(vals))
        uweight=(-1)**u*comb(h,u)%p
        c=tuple(uweight*pow(u,j,p)%p for j in range(4))
        groups.append((len(dom),u,pairs,vals,dom,c))
    buckets=[[],[]];vol=[1,1]
    for g in sorted(groups,reverse=True):
        i=int(vol[1]<vol[0])
        vol[i]*=g[0]
        if vol[i]>cap:return
        buckets[i].append(g)
    def cols(bucket):
        return [[tuple(w*t%p for w in c) for t in dom] for _,u,pairs,vals,dom,c in bucket]
    a,b=half(cols(buckets[0]),p,1),half(cols(buckets[1]),p,-1)
    for bucket,ii in zip(buckets,(compatible(a,b)[0],compatible(b,a)[0])):
        assert len(ii) and ii[0]==0
        for d,u,pairs,vals,dom,c in bucket:
            allowed={dom[j] for j in np.unique(ii%d)}
            ii=ii//d
            if len(allowed)==d:continue
            masks=np.array([i for i,t in enumerate(vals) if t in allowed],dtype=np.int64)
            rep={bytes((len(masks)+7)//8):0}
            for j,(v,_) in enumerate(pairs):
                sig=np.packbits((masks>>j)&1).tobytes()
                if sig in rep: merge(v,rep[sig])
                else: rep[sig]=v

def binary(p,items,merge):
    if not items:return
    groups=[[(0,0,0,0),c] for v,c in items]
    t=len(groups)//2
    a,b=half(groups[:t],p,1),half(groups[t:],p,-1)
    ia,jb=compatible(a,b);ib,ja=compatible(b,a)
    models=np.concatenate((ia|(jb<<t),ja|(ib<<t)))
    assert np.any(models==0)
    rep={bytes((len(models)+7)//8):0}
    for j,(v,c) in enumerate(items):
        sig=np.packbits((models>>j)&1).tobytes()
        if sig in rep:merge(v,rep[sig])
        else:rep[sig]=v

def go(n,deadline):
    par=list(range(n+1));count=0
    def root(k):
        while par[k]!=k:
            par[k]=par[par[k]];k=par[k]
        return k
    def merge(k,l):
        nonlocal count
        a,b=root(k),root(l)
        if a!=b:par[max(a,b)]=min(a,b);count+=1
    small=sorted((size(n//p,p),p,n%p) for p in P if p<=n and n%p<=3)
    broad=sorted((size(n,p),p) for p in P if p<=n)
    shifted=sorted((4*size(n-3,p),p) for p in P if p<=n and
                   (p<=3 or n%p<=2))
    gs=[p for p in reversed(P) if p<=n and n//p<=15 and n%p<=128]
    seen=set()
    rounds=0
    while monotonic()<deadline:
        old=count;rounds+=1
        for m,p,h in small:
            if m-2*count>=p+1:continue
            for u in range(h+1):
                c=Counter()
                for b,w in lucas(n//p,p):c[root(p*b+u)]+=w
                items=[(v,w%p) for v,w in c.items() if w%p]
                for i,j in scalar(p,tuple(w for v,w in items)):
                    merge(items[i][0],items[j][0])
        for p in gs:
            if monotonic()>=deadline:break
            project_groups(n,p,root,merge,65000)
        for diff,rows in ((False,broad),(True,shifted)):
            for m,p in rows:
                if monotonic()>=deadline:break
                if m>min(4*count+140,1500):break
                c={}
                if diff:
                    for k,w in lucas(n-3,p):
                        for j in range(4):
                            v=root(k+j)
                            if v:
                                t=c.setdefault(v,[0]*4)
                                t[j]=(t[j]+w)%p
                else:
                    for k,w in lucas(n,p):
                        v=root(k)
                        if not v:continue
                        t=c.setdefault(v,[0]*4)
                        for j in range(4):
                            t[j]=(t[j]+w)%p
                            w=w*(k%p)%p
                items=sorted((v,tuple(t)) for v,t in c.items() if any(t))
                if not 1<=len(items)<=30:continue
                stamp=(p,tuple(items))
                if stamp not in seen:
                    binary(p,items,merge);seen.add(stamp)
        if old==count:break
    R=[root(k) for k in range(n+1)]
    e=0
    while 2*e<=n and R[e]==R[n-e]==0:e+=1
    print(n,"free",n-count,"zero",R.count(0),"zero edge",e,"rounds",rounds,
          "fixed point" if monotonic()<deadline else "budget",flush=True)
    return R

for n in ns:
    go(n,monotonic()+5)
```
