```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import numpy as np

start = monotonic()
out = Path(mkdtemp(prefix="fourrow15-", dir="."))
print("archive directory:", out, flush=True)

@cache
def parts(n, cap=15):
    if not n:
        return ((),)
    return tuple((a,)+b for a in range(min(n,cap),0,-1) for b in parts(n-a,a))

def ns(p):
    return sum(i*a for i,a in enumerate(p))

def N(p):
    return sum(a*(a-1)//2 for a in p)

@cache
def col(p,j):
    return sum(a>=j for a in p)

@cache
def horiz(p,v):
    return len(v)<=len(p) and all(a>=b>=c for a,b,c in
        zip(p,v+(0,)*(len(p)-len(v)),p[1:]+(0,)))

@cache
def pred(u,r):
    ans=[]
    for b in parts(sum(u)-r):
        if horiz(u,b):
            S={j for j in range(1,u[0]+1) if col(u,j)>col(b,j)}
            ans.append((b,tuple(col(u,j)-col(u,j+1) for j in S if j+1 not in S)))
    return ans

@cache
def cp(p):
    return Counter((a-j+1,col(p,j)-i-1)
                   for i,a in enumerate(p) for j in range(1,a+1))

@cache
def psi(p,v):
    e=Counter()
    for i,b in enumerate(v):
        if p[i]==b:
            continue
        for j in range(1,b+1):
            if col(v,j)==col(p,j):
                l=col(v,j)-i-1
                e[b-j,l+1]+=1
                e[b-j+1,l]-=1
                e[p[i]-j,l+1]-=1
                e[p[i]-j+1,l]+=1
    return e

def contains(p,b):
    return len(b)<=len(p) and all(x>=y for x,y in zip(p,b))

def dominates(p,u):
    return all(a>=b for a,b in zip(accumulate(p+(0,)*len(u)),accumulate(u)))

# Super-fillings bound each monomial coefficient in l1 by 2^n n!.
# For Q'_u the sum of K_{tau,u}(1) is <= n! by standardization,
# and Jacobi-Trudi uses <= n! terms per Schur function.
bound=2**15*factorial(15)**3
nb=(bound.bit_length()+8)//8
bits=8*nb
half=1<<(bits-1)
biasbyte=half.to_bytes(nb,"little")

def mul(z,sh):
    for s in sh:
        z-=z<<s
    return z

def div(z,s):
    if not z:
        return 0
    a=abs(z)
    L=max(1,a.bit_length()-s+2)
    mask=(1<<L)-1
    u=-a & mask
    step=s
    while step<L:
        u=(u+(u<<step))&mask
        step*=2
    assert (u<<s)-u==a
    return -u if z>0 else u

def decode(z):
    count=(abs(z).bit_length()+bits-1)//bits+1
    raw=(z+int.from_bytes(biasbyte*count,"little")).to_bytes(nb*count,"little")
    a=[int.from_bytes(raw[i:i+nb],"little")-half for i in range(0,len(raw),nb)]
    while a and not a[-1]:
        a.pop()
    return a

U=parts(15)
I={u:i for i,u in enumerate(U)}
P=[p for p in U if len(p)==4]

def compute(targets):
    # deg_t J in monomials is <= n+n(p) by the super-filling formula.
    # Only tau <= p contribute in Schur coordinates; deg K_tau,u=n(u)-n(tau).
    # Thus deg_t A_{p,u} <= n+n(u), including for all intermediate subtargets.
    stride=16+max(map(ns,targets))
    T=[tuple(b for b in parts(n) if any(contains(u,b) for u in targets))
       for n in range(16)]
    rows={():{():1}}

    @cache
    def scaled(v,h):
        if not h:
            return rows[v]
        data={}
        for r in range(1,h+1):
            prev=scaled(v,h-r)
            if not prev:
                continue
            sh=tuple(bits*stride*j for j in range(h-r+1,h))
            for u in T[sum(v)+h]:
                z=0
                for beta,phi in pred(u,r):
                    b=prev.get(beta)
                    if b:
                        z+=mul(b,(bits*j for j in phi))
                if z:
                    data[u]=data.get(u,0)+(mul(z,sh)<<(bits*stride*(h-r)))
        return data

    for n in range(1,16):
        earlier=[]
        for p in parts(n):
            if len(p)>(4 if n==15 else 3):
                continue
            v,h=p[:-1],p[-1]
            lead=cp(p).copy()
            lead.subtract(cp(v))
            lead.subtract((j,0) for j in range(1,h+1))
            summands=[(scaled(v,h),lead,1)]
            for eta in earlier:
                if horiz(eta,v):
                    e=cp(p).copy()
                    e.subtract(cp(eta))
                    e.update(psi(eta,v))
                    summands.append((rows[eta],e,-1))
            earlier.append(p)
            denom=Counter()
            weights=[]
            for src,e,sign in summands:
                w=Counter()
                for (i,j),m in e.items():
                    w[stride*i+j]+=m
                denom |= -w
                weights.append((src,w,sign))
            num={}
            for src,w,sign in weights:
                w.update(denom)
                assert min(w.values(),default=0)>=0
                sh=tuple(bits*j for j in w.elements())
                for u,z in src.items():
                    num[u]=num.get(u,0)+sign*mul(z,sh)
            den=tuple(bits*j for j in sorted(denom.elements(),reverse=True))
            row={}
            for u,z in num.items():
                if z:
                    assert dominates(p,u)
                    for s in den:
                        z=div(z,s)
                    row[u]=z
            rows[p]=row

    archive={}
    for p in P:
        for u in targets:
            z=rows[p].get(u,0)
            assert bool(z)==dominates(p,u)
            if not z:
                continue
            a=decode(z)
            assert len(a)<=stride*(N(p)+1)
            assert max(map(abs,a))<2**31
            b=np.zeros((N(p)+1,stride),dtype=np.int32)
            b.ravel()[:len(a)]=a
            M=15+ns(u)
            assert not b[:,M+1:].any() and b[-1,M]==-1
            if p==u:
                assert z==mul(1,(bits*(stride*(a-j)+col(p,j)-i)
                                 for i,a in enumerate(p) for j in range(1,a+1)))
            if u==(1,)*15:
                assert z==mul(1,(bits*j for j in range(1,16)))<<(bits*stride*N(p))
            archive[f"{I[p]}_{I[u]}"]=b[:,:M+1].copy()
    scaled.cache_clear()
    return archive

ordered=sorted(U,key=ns)
counts=Counter()
for g in range(0,len(U),24):
    ar=compute(ordered[g:g+24])
    np.savez_compressed(out/f"group{g:03d}.npz",**ar)
    for name,b in ar.items():
        i,j=map(int,name.split("_"))
        counts[U[i][-1]]+=1
        if (U[i],U[j])==((6,4,3,2),(4,3,3,2,2,1)):
            a=[0]*(2*(b.shape[0]-1)+b.shape[1])
            for x,y in zip(*np.nonzero(b)):
                a[2*x+y]+=int(b[x,y])
            for _ in range(15):
                a=list(accumulate(a))
                assert a.pop()==0
            assert a[42]==463664115 and sum(a)==9080902656
            print("sample bidegree",(b.shape[0]-1,b.shape[1]-1),
                  "numerator signs",int((b>0).sum()),int((b<0).sum()),
                  "lowest q row",next((r,b[r,:].tolist()) for r in range(len(b)) if b[r].any()),
                  flush=True)
    print("saved group",g,"nonzero entries",len(ar),"cumulative seconds",
          round(monotonic()-start,1),flush=True)
print("complete",out,dict(counts),flush=True)
```
