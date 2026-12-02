```python
from functools import cache
from math import comb
from collections import Counter
from time import monotonic
import numpy as np

def dimension_certificate(R,k):
    d,m=R-1,(R-1)//2
    probes={7:[(11,256),(19,32)],8:[(5,256),(1,4)],
            9:[(9,2048),(17,128),(31,32)],10:[(9,2048),(19,256),(7,16)]}[R]
    A=max(4,R-k-2)
    B=max(5,k+1)
    f=B-2
    D=(A+d-1)*d
    nodes=range(2,B+D+2)
    N=len(nodes)
    def vector(fun):
        return np.array([fun(z) for z in nodes],dtype=object)
    @cache
    def G(u,h,q):
        if h==0 or u==h: return 1
        return G(u-1,h-1,q)+q**h*G(u-1,h,q)
    @cache
    def gv(u,h):
        return vector(lambda q:G(u,h,q))
    @cache
    def pts(u):
        return vector(lambda q:(q**u-1)//(q-1))
    @cache
    def span(u,j):
        return (np.array([comb(n,j) for n in pts(u)],dtype=object) -
                sum(gv(u,h)*span(h,j) for h in range(u))) if u<=j else 0
    @cache
    def fac(h,aug):
        n=h-1+aug
        return tuple((-1)**(h+1+i)*comb(n-i,i) for i in range(n//2+1))
    def add(out,P,weights):
        for i,c in enumerate(P):
            for j,w in enumerate(weights):
                out[i+j]=out[i+j]+w*c
    @cache
    def boolean(j):
        if not j: return (1,)
        out=[0]*(j//2+1)
        for h in range(j):
            add(out,boolean(h),[comb(j,h)*w for w in fac(j-h,1)])
        return tuple(out)

    # Symmetry exchanges field variables and dimension indices simultaneously.
    def oriented(P,flip):
        return [c.T if flip and isinstance(c,np.ndarray) else c for c in P]
    pieces,W={},{}
    for H in range(d+1):
        for v in range(H//2+1):
            u=H-v
            own=[]
            for j in range(H,min(d+1,H+k)):
                cnt=sum(span(u,l)[:,None]*span(v,j-l)[None,:] for l in range(u,j-v+1))
                if np.any(cnt):
                    own.append((j,[c*cnt for c in boolean(j)]))
            pieces[u,v]=own
            h=H+k
            elig=pts(u)[:,None]+pts(v)[None,:]>=h
            if h<=d and np.any(elig):
                out=[0]*(h//2+1)
                for s in range(u+1):
                    for t in range(v+1):
                        wt=gv(u,s)[:,None]*gv(v,t)[None,:]
                        for j,F in pieces[max(s,t),min(s,t)]:
                            add(out,oriented(F,s<t),[w*wt for w in fac(h-j,1)])
                own.append((h,[c*elig for c in out]))
            g=[0]*(m+1)
            for j,F in own:
                add(g,F,fac(R-j,0))
            if own:
                W[u,v]=g
                if u!=v: W[v,u]=oriented(g,True)
    del pieces
    @cache
    def sel(a,i,s):
        z=s-i
        if not 0<=z<=a: return None
        return gv(a,z)*vector(lambda q:q**(i*(a-z)))
    def transform(raw):
        co=raw.copy()
        tail=raw[f:]
        for l in range(f,len(raw)):
            co[l]=tail[0]
            tail=tail[1:]-tail[:-1]
        return co

    labels=[(a,0) for a in range(2,A)]+[(A,i) for i in range(d+1)]
    stats=Counter()
    first={}
    for ix,(a,i) in enumerate(labels):
        for b,j in labels[:ix+1]:
            if i+j>d or a+b+k<R: continue
            da=(a+i-1)*d
            db=(b+j-1)*d
            nq,np_=da+f+2,db+f+2
            g=np.zeros((nq,np_,m+1),dtype=object)
            for (s,t),P in W.items():
                l,r=sel(a,i,s),sel(b,j,t)
                if l is None or r is None: continue
                wt=l[:nq,None]*r[None,:np_]
                for h,c in enumerate(P):
                    if isinstance(c,np.ndarray):
                        g[:,:,h]+=wt*c[:nq,:np_]
                    elif c:
                        g[:,:,h]+=wt*c
            co=transform(transform(g).swapaxes(0,1)).swapaxes(0,1)
            assert not np.any(co[-1]) and not np.any(co[:,-1]),(R,k,a,i,b,j)
            co=co[:-1,:-1]
            feasible=np.ones(co.shape[:2],dtype=bool)
            if i==0 and j==0:
                feasible[:f,:f]=pts(a)[:f,None]+pts(b)[None,:f]>=R
            strict=np.zeros_like(feasible)
            if i==0 and j==0: strict[:f+1,:f+1]=True
            strict &= feasible
            active=np.any(co!=0,axis=2)&feasible
            mult=1 if (a,i)==(b,j) else 2
            stats["slots"]+=mult
            stats["anchors"]+=mult*int(strict.sum())
            stats["nonzero"]+=mult*int(active.sum())
            vals=[co[:,:,0],co[:,:,m]]
            for l,(n,e) in enumerate(probes,1):
                vals.append(sum((-1)**(h+l)*n**h*e**(m-h)*co[:,:,h] for h in range(m+1)))
            for h,val in enumerate(vals):
                fail=((val<0)&active)|((val<=0)&strict)
                if np.any(fail):
                    stats["failures"]+=mult*int(fail.sum())
                    s,t=np.argwhere(fail)[0]
                    first.setdefault(h,(a,i,b,j,int(s),int(t),tuple(co[s,t])))
    return A,B,stats,first

start=monotonic()
for R in (7,8,9,10):
    total=Counter()
    for k in range(1,R-2):
        A,B,stats,first=dimension_certificate(R,k)
        total.update(stats)
        print("R,k,dimension anchor,field anchor,counts,first failure,seconds:",
              R,k,A,B,dict(stats),first,round(monotonic()-start,1),flush=True)
    print("rank total",R,dict(total),flush=True)
```
