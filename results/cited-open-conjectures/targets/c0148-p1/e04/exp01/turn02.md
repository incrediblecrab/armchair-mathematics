```python
from collections import Counter
from functools import cache
from itertools import permutations, accumulate
from math import factorial
from time import monotonic
import numpy as np

@cache
def partitions(n, cap):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(min(n,cap),0,-1)
                 for p in partitions(n-i,i))

@cache
def diagram(p):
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
    ans=[]
    for v in strips(p,r):
        top,bot=diagram(p),diagram(v)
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
        ans.append((v,tuple((a,b,e) for (a,b),e in w.items() if e)))
    return tuple(ans)

@cache
def extraction(lam):
    eta=tuple(i-1 for i in lam if i>1)
    w=Counter()
    for k in range(sum(eta)+1):
        for v in strips(eta,k):
            for perm in permutations(range(len(v))):
                hs=[a-i+perm[i] for i,a in enumerate(v)]
                if min(hs,default=0)>=0:
                    inv=sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
                    w[tuple(sorted(filter(None,hs),reverse=True))]+=(-1)**(inv+k)
    return tuple((rho,z) for rho,z in w.items() if z)

def numer(mu,targets):
    n=sum(mu)
    A=sum(v*(v-1)//2 for v in mu)
    R=n+sum(i*v for i,v in enumerate(mu))
    K=A+1
    width=8*((((factorial(n)<<n).bit_length()+1)+7)//8)
    base=1<<width
    count=K*(R+1)
    bits=width*count
    mask=(1<<bits)-1
    bias=(base//2)*(mask//(base-1))
    @cache
    def F(p,rho):
        if not rho:
            x=1
            for i,j in diagram(p):
                x=((x<<(width*j))-(x<<(width*K*(i+1))))&mask
            return x
        z=0
        for v,fac in edges(p,rho[0]):
            x=F(v,rho[1:])
            for a,b,e in fac:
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
            z+=x
        return z&mask
    out={}
    for lam in targets:
        z=sum(c*F(mu,rho) for rho,c in extraction(lam))
        raw=((z+bias)&mask).to_bytes(bits//8,'little')
        step=width//8
        f={}
        for k in range(count):
            v=int.from_bytes(raw[k*step:(k+1)*step],'little')-base//2
            if v:
                f[k%K,R-k//K]=(-1)**n*v
        out[lam]=f
    F.cache_clear()
    return out,R

def normalized(f,n,d):
    v=[0]*(1+max(a+j*d for a,j in f))
    for (a,j),c in f.items():
        v[a+j*d]+=c
    for _ in range(n):
        v=list(accumulate(v))
    assert not any(v[-n:])
    return v[:-n]

def certificate(mu,lam,f,R,H):
    # For m=s*d+h write y=d-1-h. For d>=2H+1, H>=max a,
    # j<s are fully active, j>s inactive in the binomial convolution.
    # At h>=H, j=s is fully active too. Thus on each of the regions
    # below the coefficient is a polynomial of total degree <= n-1.
    n=sum(mu)
    g=n-1
    D=2*H+1
    side=[]
    mid=np.zeros((n,n,R+1),dtype=object)
    zero_diag_survived=False
    for d in range(1,D+n):
        v=normalized(f,n,d)
        if v and min(v)<0:
            i=next(i for i,c in enumerate(v) if c<0)
            raise ArithmeticError(("NEGATIVE",mu,lam,d,i-d*R,v[i]))
        if not zero_diag_survived and any(a==d*(l+1) for a,l in diagram(mu).values()):
            zero_diag_survived=any(v)
        if d>=D:
            t=d-D
            assert len(v)<=(R+1)*d
            T=np.array(v+[0]*((R+1)*d-len(v)),dtype=object).reshape(R+1,d)
            # Fixed h<H or fixed y<H, increasing d.
            side.append(np.concatenate((T[:,:H],T[:,-H:]),axis=1))
            for u in range(t+1):
                mid[u,t-u]=T[:,H+u]
    failures=[]
    line=np.stack(side)
    for k in range(n):
        if np.any(line[0]<0):
            s,h=map(int,np.argwhere(line[0]<0)[0])
            failures.append(("edge",k,s,h,int(line[0,s,h])))
            break
        line=line[1:]-line[:-1]
    # Mixed forward differences at h=y=H. Only total order <=g is needed.
    for j in range(n):
        line=mid[:n-j,0,:]
        for i in range(n-j):
            if np.any(line[0]<0):
                s=int(np.flatnonzero(line[0]<0)[0])
                failures.append(("interior",i,j,s,int(line[0,s])))
                break
            line=line[1:]-line[:-1]
        if failures and failures[-1][0]=="interior":
            break
        mid=mid[:,1:,:]-mid[:,:-1,:]
    return failures,zero_diag_survived,D+n-1

def search():
    start=monotonic()
    totals=Counter()
    firstfails=[]
    for n in range(12,19):
        targets=[p for p in partitions(n,n) if 1<=n-len(p)<=4]
        shapes=sorted((p for p in partitions(n,n) if len(p)>1 and p[0]>=3 and p[1]>=2),
                      key=lambda p:(-len(set(p)),p))
        if n>12:
            shapes=shapes[:8]
        local=Counter()
        cutoff=0
        for mu in shapes:
            fs,R=numer(mu,targets)
            for lam,f in fs.items():
                if not f:
                    local["identically_zero"]+=1
                    continue
                H=max(1,max(a for a,j in f))
                fail,survived,dmax=certificate(mu,lam,f,R,H)
                cutoff=max(cutoff,dmax)
                local["full_polynomials_checked"]+=dmax
                local["nonzero_generic_pairs"]+=1
                if not fail:
                    local["certified_all_d"]+=1
                    if survived:
                        local["certified_with_zero_diagonal_survival"]+=1
                else:
                    local["inconclusive_differences"]+=1
                    if len(firstfails)<4:
                        firstfails.append((mu,lam,H,fail))
            local["completed_shapes"]+=1
            if monotonic()-start>235:
                break
        totals.update(local)
        print("n",n,dict(local),"largest sampled d",cutoff,
              "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>235:
            break
    print("TOTAL",dict(totals),"first failed sufficient tests",firstfails,flush=True)

search()
```
