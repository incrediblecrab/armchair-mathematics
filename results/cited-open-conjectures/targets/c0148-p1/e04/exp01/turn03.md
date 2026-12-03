```python
from collections import Counter
from functools import cache
from itertools import permutations, accumulate
from math import factorial, comb
from time import monotonic
import numpy as np

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((a,)+p for a in range(min(n,cap),0,-1)
                 for p in parts(n-a,a))

@cache
def cells(p):
    return {(i,j):(v-1-j,sum(w>j for w in p[i+1:]))
            for i,v in enumerate(p) for j in range(v)}

@cache
def strips(p,r):
    if not r:
        return (p,)
    if not p:
        return ()
    gap=p[0]-(p[1] if len(p)>1 else 0)
    return tuple(((p[0]-k,) if p[0]>k else ())+v
                 for k in range(min(r,gap)+1) for v in strips(p[1:],r-k))

@cache
def edges(p,r):
    out=[]
    for v in strips(p,r):
        top,bot=cells(p),cells(v)
        new=top.keys()-bot.keys()
        rows={i for i,j in new}
        cols={j for i,j in new}
        w=Counter()
        for (i,j),(a,l) in top.items():
            prime=i in rows and j not in cols
            w[a+prime,l+(not prime)]+=1
            if (i,j) in bot:
                b,k=bot[i,j]
                w[b+prime,k+(not prime)]-=1
        out.append((v,tuple((a,b,e) for (a,b),e in w.items() if e)))
    return tuple(out)

@cache
def extraction(eta):
    w=Counter()
    for k in range(sum(eta)+1):
        for v in strips(eta,k):
            for perm in permutations(range(len(v))):
                hs=[a-i+perm[i] for i,a in enumerate(v)]
                if min(hs,default=0)>=0:
                    inv=sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
                    w[tuple(sorted(filter(None,hs),reverse=True))]+=(-1)**(inv+k)
    return tuple((rho,z) for rho,z in w.items() if z)

def numer(mu):
    n=sum(mu)
    A=sum(v*(v-1)//2 for v in mu)
    R=n+sum(i*v for i,v in enumerate(mu))
    # Every subdiagram obtained by removing <=4 cells retains this core.
    # Its q^j-t^(i+1) factors, j>0, are coprime to all Pieri denominators.
    core={(i,j) for i,j in cells(mu) if j and sum(max(v-j,0) for v in mu[i:])>4}
    fac=tuple(sorted((j,i+1) for i,j in core))
    K=1+A-sum(j for j,k in fac)
    S=R-sum(k for j,k in fac)
    k=n-len(fac)
    # After reversing t, inverse core factors are geometric series in
    # q^j z^(i+1). At q-degree <=K-1 at most binom(K-1+|core|,|core|)
    # tuples of geometric-series indices contribute to any coefficient.
    bound=(factorial(n)<<n)*comb(K-1+len(fac),len(fac))
    width=8*((bound.bit_length()+1+7)//8)
    base=1<<width
    count=K*(S+1)
    bits=width*count
    mask=(1<<bits)-1
    bias=(base//2)*(mask//(base-1))
    @cache
    def F(p,rho):
        if not rho:
            value=1
            for i,j in cells(p).keys()-core:
                value=((value<<(width*j))-(value<<(width*K*(i+1))))&mask
            return value
        total=0
        for v,weights in edges(p,rho[0]):
            x=F(v,rho[1:])
            for a,b,e in weights:
                h=width*(a+K*b)
                assert h>0
                for _ in range(abs(e)):
                    if e>0:
                        x=(x-(x<<h))&mask
                    else:
                        u=h
                        while u<bits:
                            x=(x+(x<<u))&mask
                            u*=2
            total+=x
        return total&mask
    out={}
    for b in range(1,5):
        for eta in parts(b,b):
            lam=tuple(x+1 for x in eta)+(1,)*(n-b-len(eta))
            value=sum(c*F(mu,rho) for rho,c in extraction(eta))
            raw=((value+bias)&mask).to_bytes(bits//8,'little')
            step=width//8
            f={}
            for i in range(count):
                v=int.from_bytes(raw[i*step:(i+1)*step],'little')-base//2
                if v:
                    f[i%K,S-i//K]=(-1)**k*v
            out[lam]=f
    F.cache_clear()
    return out,fac,R

def restore(f,fac):
    for a,b in fac:
        g=Counter(f)
        for (i,j),c in f.items():
            g[i+a,j+b]-=c
        f={ij:c for ij,c in g.items() if c}
    return f

def norm(f,k,d):
    v=[0]*(1+max(a+j*d for a,j in f))
    for (a,j),c in f.items():
        v[a+j*d]+=c
    for _ in range(k):
        v=list(accumulate(v))
    assert k>0 and not any(v[-k:])
    return v[:-k]

def cert(f,k):
    lo=min(a for a,j in f)
    bot=min(j for a,j in f)
    f={(a-lo,j-bot):c for (a,j),c in f.items()}
    H=max(1,max(a for a,j in f))
    S=max(j for a,j in f)
    D=H+1
    # m=s*d+h. At d>=D all j<s are active and all j>s inactive.
    # Only two regions are needed: h fixed <H; or h=H+u,d=H+1+u+y.
    side=[]
    mid=np.zeros((k,k,S+1),dtype=object)
    for d in range(1,D+k):
        v=norm(f,k,d)
        if v and min(v)<0:
            i=next(i for i,c in enumerate(v) if c<0)
            return ("negative",d,i+lo+bot*d,v[i])
        if d>=D:
            t=d-D
            assert len(v)<=(S+1)*d
            T=np.array(v+[0]*((S+1)*d-len(v)),dtype=object).reshape(S+1,d)
            side.append(T[:,:H])
            for u in range(t+1):
                mid[u,t-u]=T[:,H+u]
    line=np.stack(side)
    for i in range(k):
        if np.any(line[0]<0):
            return ("difference",)
        line=line[1:]-line[:-1]
    for j in range(k):
        line=mid[:k-j,0,:]
        for i in range(k-j):
            if np.any(line[0]<0):
                return ("difference",)
            line=line[1:]-line[:-1]
        mid=mid[:,1:,:]-mid[:,:-1,:]
    return ("all",)

def staircase_plus(n):
    r=1
    while (r+1)*(r+2)//2<=n:
        r+=1
    return (r+n-r*(r+1)//2,)+tuple(range(r-1,0,-1))

def search():
    start=monotonic()
    totals=Counter()
    for n in (12,19,20,21,22,23,24,25,26,27,28,29,30,13,14,15,16,17):
        if n==12:
            shapes=[(5,4,2,1)]
        elif n>=19:
            shapes=[staircase_plus(n)]
        else:
            shapes=sorted((p for p in parts(n,n) if len(p)>1 and p[0]>=3 and p[1]>=2),
                          key=lambda p:(-len(set(p)),p))
        loc=Counter()
        for mu in shapes:
            fs,fac,R=numer(mu)
            for lam,f in fs.items():
                if not f:
                    loc["generic_zero"]+=1
                    continue
                ans=cert(f,n-len(fac))
                if ans[0]=="all":
                    loc["core_certified"]+=1
                else:
                    loc["fallback"]+=1
                    full=restore(f,fac)
                    if ans[0]=="negative":
                        d=ans[1]
                        v=norm(full,n,d)
                        if v and min(v)<0:
                            i=next(i for i,c in enumerate(v) if c<0)
                            print("NEGATIVE",mu,lam,d,i-d*R,v[i],flush=True)
                            return
                    ans=cert(full,n)
                    if ans[0]=="negative":
                        _,d,i,c=ans
                        print("NEGATIVE",mu,lam,d,i-d*R,c,flush=True)
                        return
                    loc["full_certified" if ans[0]=="all" else "unresolved"]+=1
                if n==12 and lam==(3,2,2,1,1,1,1,1):
                    v=norm(restore(f,fac),n,1)
                    print("example q^R C_1",mu,lam,R,
                          [(i,c) for i,c in enumerate(v) if c],flush=True)
            loc["shapes"]+=1
            if monotonic()-start>235:
                break
        totals.update(loc)
        print("n",n,dict(loc),"planned shapes",len(shapes),"elapsed",
              round(monotonic()-start,1),flush=True)
        if monotonic()-start>235:
            break
    print("TOTAL",dict(totals),flush=True)

search()
```
