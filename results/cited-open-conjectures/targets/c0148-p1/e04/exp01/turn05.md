```python
from collections import Counter
from functools import cache
from itertools import permutations, accumulate
from math import comb, factorial
from time import monotonic
import numpy as np

etas = [(1,), (2,), (1,1), (3,), (2,1), (1,1,1),
        (4,), (3,1), (2,2), (2,1,1), (1,1,1,1)]

@cache
def cells(p):
    return {(i,j):(v-1-j,sum(w>j for w in p[i+1:]))
            for i,v in enumerate(p) for j in range(v)}

@cache
def strips(p,r):
    if not r: return (p,)
    if not p: return ()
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

@cache
def values(z):
    a=7+z
    mu=(a,3,2,1)
    n=a+6
    core={(0,j) for j in range(1,a-4)}
    K=4*a-5
    S=21
    bound=(factorial(n)<<n)*comb(K-1+len(core),len(core))
    width=8*((bound.bit_length()+8)//8)
    base=1<<width
    bits=width*K*(S+1)
    mask=(1<<bits)-1
    bias=(base//2)*(mask//(base-1))
    @cache
    def F(p,rho):
        if not rho:
            x=1
            for i,j in cells(p).keys()-core:
                x=((x<<(width*j))-(x<<(width*K*(i+1))))&mask
            return x
        ans=0
        for v,fac in edges(p,rho[0]):
            x=F(v,rho[1:])
            for i,j,e in fac:
                h=width*(i+j*K)
                for _ in range(abs(e)):
                    if e>0: x=(x-(x<<h))&mask
                    else:
                        u=h
                        while u<bits:
                            x=(x+(x<<u))&mask
                            u*=2
            ans+=x
        return ans&mask
    out=[]
    for eta in etas:
        y=sum(c*F(mu,rho) for rho,c in extraction(eta))
        raw=((y+bias)&mask).to_bytes(bits//8,'little')
        step=width//8
        f={}
        for i in range(K*(S+1)):
            c=base//2-int.from_bytes(raw[i*step:(i+1)*step],'little')
            if c: f[i%K,S-i//K]=c
        out.append(f)
    F.cache_clear()
    return out

def difference(f,g,r):
    # E-q^r acting on the sequence, evaluated at this index.
    v=Counter(g)
    for (a,j),c in f.items(): v[a+r,j]-=c
    return {ij:c for ij,c in v.items() if c}

def normalized(f,d):
    v=[0]*(1+max(a+j*d for a,j in f))
    for (a,j),c in f.items(): v[a+j*d]+=c
    for _ in range(11): v=list(accumulate(v))
    assert not any(v[-11:])
    return v[:-11]

def certify(f):
    if not f: return "all"
    lo=min(a for a,j in f)
    bot=min(j for a,j in f)
    f={(a-lo,j-bot):c for (a,j),c in f.items()}
    H=max(1,max(a for a,j in f))
    S=max(j for a,j in f)
    side=[]
    mid=np.zeros((11,11,S+1),dtype=object)
    for d in range(1,H+13):
        v=normalized(f,d)
        if v and min(v)<0:
            i=next(i for i,c in enumerate(v) if c<0)
            return ("negative auxiliary",d,i+lo+bot*d,v[i])
        if d>=H+1 and d<=H+11:
            j=d-H-1
            assert len(v)<=(S+1)*d
            T=np.array(v+[0]*((S+1)*d-len(v)),dtype=object).reshape(S+1,d)
            side.append(T[:,:H])
            for u in range(j+1): mid[u,j-u]=T[:,H+u]
    line=np.stack(side)
    for i in range(11):
        if np.any(line[0]<0): return "inconclusive edge"
        line=line[1:]-line[:-1]
    for j in range(11):
        line=mid[:11-j,0,:]
        for i in range(11-j):
            if np.any(line[0]<0): return "inconclusive middle"
            line=line[1:]-line[:-1]
        mid=mid[:,1:,:]-mid[:,:-1,:]
    return "all"

def experiment():
    start=monotonic()
    totals=Counter()
    for idx,eta in enumerate(etas):
        found=False
        for Z in (0,4,12):
            @cache
            def aux(subset,z):
                if not subset: return values(z)[idx]
                r=subset[-1]
                return difference(aux(subset[:-1],z),aux(subset[:-1],z+1),r)
            # Turn 4 proved degree <=4 in U=q^z with denominator
            # independent of U. Check the resulting annihilator as well.
            assert not aux((0,1,2,3,4),Z)
            @cache
            def check(subset):
                return certify(aux(subset,Z))
            def path(seq):
                if check(tuple(sorted(seq)))!="all": return None
                if len(seq)==4:
                    return seq+tuple(set(range(5))-set(seq))
                for r in range(5):
                    if r not in seq:
                        u=path(seq+(r,))
                        if u is not None: return u
                return None
            order=path(())
            if order is not None:
                assert all(certify(values(z)[idx])=="all" for z in range(Z))
                # Newton basis: h_{z-Z-i}(q^r0,...,q^ri) times
                # (prod_{j<i}(E-q^rj) G)(Z), for i=0,...,4.
                print("ALL a>=7, ALL d>=1",eta,"start",Z,"node exponents",order,
                      "auxiliaries tested",check.cache_info().currsize,flush=True)
                totals["two_parameter_certificates"]+=1
                found=True
                break
            print("no Newton path",eta,"start",Z,"single differences",
                  [check((i,)) for i in range(5)],flush=True)
        if not found: totals["unresolved"]+=1
        aux.cache_clear()
        check.cache_clear()
    print("TOTAL",dict(totals),"seconds",round(monotonic()-start,1),flush=True)

experiment()
```
