```python
from collections import Counter
from functools import cache
from itertools import product, combinations
from math import comb, factorial, prod
from random import Random
import numpy as np

def le(x,y):
    return len(x)<=len(y) and all(a<=b for a,b in zip(x,y))

@cache
def ci(v,q):
    u=(1,)
    for d in (2,)*q+(3,)*(v-q):
        u=tuple(sum(u[max(0,i-d+1):i+1]) for i in range(len(u)+d-1))
    return u

def trim(h):
    j=len(h)
    while j and h[j-1]==0: j-=1
    return tuple(h[:j])

def link(h,u):
    assert len(h)<=len(u)
    return tuple(a-b for a,b in zip(u,(tuple(h)+(0,)*(len(u)-len(h)))[::-1]))

@cache
def M(i,n):
    if i==0 or n==0: return 5 if n else 0
    z=0
    for j in range(i,0,-1):
        if not n: break
        t=j
        while comb(t+1,j)<=n: t+=1
        z+=comb(t+1,j+1); n-=comb(t,j)
    return z-int(i>=2)

def growth(h):
    return min(h,default=0)>=0 and (not h or h[0]==1) and all(
        y<=M(i,x) for i,(x,y) in enumerate(zip(h,h[1:])))

@cache
def fits(h,v,q):
    u=ci(v,q)
    if not le(h,u): return False
    for x in (h,trim(link(h,u))):
        if not growth(x): return False
        if not x: continue
        e=x[1] if len(x)>1 else 0
        n=x[2] if len(x)>2 else 0
        hq=next(a for a in range(e+1) if comb(e-a+1,2)<=n)
        nq=max(hq,q-v+e)
        if (e,nq)!=(v,q) and not fits(x,e,nq): return False
    return True

def passes(rows,q):
    old=(0,)*len(rows[0]); last=None
    for j,h in enumerate(rows,1):
        d=tuple(y-x for x,y in zip(old,h))[::-1]
        if (h[-1]!=j or min(d)<0 or not fits(trim(h),5,q)
            or not fits(trim(d),5,q) or (last is not None and not le(d,last))):
            return False
        old,last=h,d
    return rows[0]==rows[0][::-1]

def mincaps(caps):
    out=[]
    for h in sorted(caps,key=lambda h:(sum(h),h)):
        if not any(le(x,h) for x in out): out.append(h)
    return out

# On the minimal monomial controls, compute ACTUAL chains in the monomial
# complete intersection by multiplying all monomials by each prefix of
# independent linear combinations of the selected cubics, over F_1009.
def exact_chain(box,es,q,seed):
    rng=Random(seed); p=1009; D=10-q; k=len(es)
    deg=[tuple(m for m in box if sum(m)==i) for i in range(D+1)]
    pos=[{m:i for i,m in enumerate(g)} for g in deg]
    piv=[{} for _ in range(D-2)]
    rows=[]
    for j in range(k):
        cf=[rng.randrange(p) for _ in range(k)]
        for n in range(D-2):
            for m in deg[n]:
                x=np.zeros(len(deg[n+3]),dtype=np.int64)
                for c,e in zip(cf,es):
                    i=pos[n+3].get(tuple(a+b for a,b in zip(e,m)))
                    if i is not None: x[i]=c
                while (ids:=np.flatnonzero(x)).size:
                    t=int(ids[0]); a=int(x[t])
                    if t not in piv[n]:
                        piv[n][t]=(x*pow(a,-1,p))%p
                        break
                    x=(x-a*piv[n][t])%p
        rows.append(tuple(len(z) for z in piv[::-1]))
    return rows

for q,k in ((1,2),(0,7)):
    box=tuple(product(*(range(d) for d in (2,)*q+(3,)*(5-q))))
    cub=tuple(sorted((m for m in box if sum(m)==3),reverse=True))
    masks=[sum(1<<j for j,m in enumerate(box) if le(e,m)) for e in cub]
    cuts=[sum(1<<j for j,m in enumerate(box) if sum(m)==10-q-i) for i in range(8-q)]
    profiles=Counter(); rep={}
    def enumerate_unions(start,left,bits,which):
        if not left:
            h=tuple((c&bits).bit_count() for c in cuts)
            profiles[h]+=1
            if h not in rep: rep[h]=which
            return
        for i in range(start,len(cub)-left+1):
            enumerate_unions(i+1,left-1,bits|masks[i],which+(i,))
    enumerate_unions(0,k,0,())
    assert sum(profiles.values())==comb(len(cub),k)
    minimal=mincaps(profiles)
    print("q,k, all monomial systems, distinct terminal rows, minimal caps:",
          q,k,sum(profiles.values()),len(profiles),minimal,flush=True)
    for h in minimal:
        es=tuple(cub[i] for i in rep[h])
        for seed in range(32):
            rows=exact_chain(box,es,q,seed)
            if rows[-1]==h and passes(rows,q): break
        else: raise AssertionError((q,es,h))
        print("actual modular chain: q, seed, exponents, rows",q,seed,es,rows,flush=True)

# A geometric equality control for the mixed pencil, over Qbar.
box=tuple(product(range(2),range(3),range(3),range(3),range(3)))
e=(1,2,0,0,0); f=(1,1,1,0,0)
Z=tuple(m for m in box if not le(e,m) and not le(f,m))
basis=sorted((m for m in Z if sum(m)<=3),key=lambda m:(sum(m),m))
def newton(m,t):
    return prod(ti-j for mi,ti in zip(m,t) for j in range(mi))
assert all(newton(m,t)==0 for i,t in enumerate(basis) for m in basis[i+1:])
det=prod(newton(m,m) for m in basis)
assert det==prod(factorial(i) for m in basis for i in m)
omega=sorted((m for m in product(range(4),repeat=6) if sum(m)==3 and 3 not in m[1:5]),
             reverse=True)[7]
print("omega'_8, H', actual |Z|, Newton minor order and determinant:",
      omega,sum(n*3**(4-i) for i,n in enumerate(omega[:5])),len(Z),len(basis),det)

# An explicit numerical witness for the unresolved pure branch.
a=(1,5,15,25,30,26,16,7,0,0,0)
b=link(a,ci(5,0))
rows=[(1,5,15,15,15,15,5,1)]+[(1,5,15,15,16,17,7,j) for j in range(2,8)]
assert passes(rows,0) and le(rows[-1],a) and fits(trim(a),5,0) and fits(trim(b),5,0)
print("pure numerical control: a,b,lengths,cubic evaluation rank IF realized,chain:",
      a,b,sum(a),sum(b),sum(b[:4]),rows)
```
