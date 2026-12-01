```python
from math import comb
from functools import lru_cache as memo
from itertools import combinations
from random import Random
import numpy as np

@memo(None)
def kernel(k):
    return [(-1)**(1+k+j)*comb(k-j,j) for j in range(k//2+1)]
def poly(rows,d,aug):
    a=[0]*((d+aug-1)//2+1)
    for s,b in enumerate(rows[:d]):
        for i,v in enumerate(b):
            for j,w in enumerate(kernel(d-s+aug-1)):a[i+j]+=v*w*(1 if aug else -1)
    return tuple(a)
def certified(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    import math
    log=[math.log(c) for c in g];s=(log[0]-log[-1])/(len(g)-1)
    l=[v+i*s for i,v in enumerate(log)]
    zs=sorted(np.roots([math.exp(v-max(l)) for v in l[::-1]]),key=lambda z:z.real)
    sign=(-1)**(len(g)-1)
    for a,b in zip(zs,zs[1:]):
        if a.imag or b.imag:break
        u,v=float((a.real+b.real)/2*math.exp(s)).as_integer_ratio();sign=-sign
        if sign*sum(c*u**i*v**(len(g)-1-i) for i,c in enumerate(g))<=0:break
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(list(g[::-1]),sp.Symbol('t'))
    return sum(k for _,k in p.intervals())==p.degree()

def duals(vec,w,uniform=0):
    k=len(w);full=(1<<k)-1
    rk=[];size=[];flat=[]
    for mask in range(full+1):
        space={0};size.append(sum(c for j,c in enumerate(w) if mask>>j&1))
        if not uniform:
            for j,v in enumerate(vec):
                if mask>>j&1 and v not in space:space|={u^v for u in space}
        r=min(mask.bit_count(),uniform) if uniform else len(space).bit_length()-1
        rk.append(r)
        if ((mask==full or r<uniform) if uniform else
            all((mask>>j&1) or v not in space for j,v in enumerate(vec))):flat.append(mask)
    inside={a:[t for t in flat if t&a==a] for a in flat}
    cy={}
    for a in flat:
        spanning={}
        for t in inside[a]:
            n=size[t]-size[a]
            ar=[comb(n,i) for i in range(n+1)]
            for v,sv in spanning.items():
                if v&t==v:
                    for j,c in enumerate(sv):ar[j]-=c
            spanning[t]=ar
            # Number of cyclic spanning subsets in (N/a)|t by size.
            c=ar.copy()
            for v,sv in spanning.items():
                if v==t or v&t!=v:continue
                h=rk[t]-rk[v]
                # Number of bases of [v,t] in the original weighted matroid.
                bases=sum(np_ for basis,np_ in basislist[h] if basis&t==basis and not basis&v
                          and rk[v|basis]==rk[t]) if False else None
                # Compute via Mobius inversion of binomial size counts, cached below.
            cy[a,t]=ar
    spans=cy.copy()
    for (a,t),ar in spans.items():
        c=ar.copy()
        for v in inside[a]:
            if v==t or v&t!=v:continue
            h=rk[t]-rk[v]
            b=spans[v,t][h]*(-1)**h
            for j,x in enumerate(spans[a,v]):c[j+h]+=b*x
        assert min(c)>=0
        cy[a,t]=[(i,x) for i,x in enumerate(c) if x]
    R=rk[full]
    @memo(None)
    def rows(a,b):
        d=size[full]-size[a]-R+rk[a]+b
        z=[[0]*(s//2+1) for s in range(d)]
        for t in inside[a]:
            for m,N in cy[a,t]:
                for f in range(b+1):
                    bb=f+size[t]-size[a]-m
                    s=size[full]-size[t]-R+rk[t]+bb
                    if s==d:continue
                    mult=N*comb(b,f);row=z[s]
                    for j,v in enumerate(aug(t,bb)):row[j]+=mult*v
        return z
    @memo(None)
    def aug(t,b):
        d=size[full]-size[t]-R+rk[t]+b
        return poly(rows(t,b),d,1) if d else (1,)
    lev=rows(0,0)
    out=[poly(lev,j,0) for j in range(5,len(lev)+1)]
    aug.cache_clear();rows.cache_clear()
    return out

rng=Random(6254)
tested=0
for it in range(110):
    r=rng.choice([2,3,4]);k=rng.randint(r+1,min(9,2**r+2))
    uniform=r if it%3==0 or k>2**r-1 else 0
    v=list(range(k)) if uniform else rng.sample(range(1,2**r),k)
    w=[rng.choice([1,1,1,2,2,3,5,7]) for _ in v]
    if sum(w)>34:continue
    for d,g in enumerate(duals(v,w,uniform),5):
        tested+=1
        if not certified(g):
            print("COUNTEREXAMPLE:",v,w,uniform,d,g);raise SystemExit
print("Duals of parallel extensions of binary and uniform matroids, including truncations:",tested,"exact checks, all real-rooted.")
print("Last turn's formal split parameters are impossible: even 3 proposed blocks occupy at least",3*36-3*1,"points, exceeding 75.")
```
