```python
from functools import lru_cache as C
from collections import Counter
from itertools import product
from math import comb
import random,time,numpy as np,sympy as sp

# Union of the projective points of three subspaces over F_q.
# n[1..7]: common coordinate summands with given membership mask;
# n[8]: number of two-dimensional summands carrying three distinct lines.
def rank(n):return sum(n[1:])+n[8]
def dim(n,m):
    return sum(n[j] for j in range(1,8) if j&m==m)+(n[8] if m in (1,2,4) else 0)
@C(None)
def hyp(n,q):
    r=rank(n)
    dims=[0]+[dim(n,j) for j in range(1,8)]
    occ=[j for j in range(1,8) if n[j]]
    b=q**n[8]-1
    out=Counter()
    for bits in range(1<<len(occ)):
        flags=[occ[i] for i in range(len(occ)) if bits>>i&1]
        wt=1
        for j in flags:wt*=q**n[j]-1
        dd=[0]+[dims[j]-any(k&j==j for k in flags) for j in range(1,8)]
        activity=0
        for j in flags:activity|=j
        for t,(act,mult) in enumerate(((0,1),(5,b),(6,b),(3,b),(7,(q-2)*b),(7,b*(b+1-q)))):
            if not mult or not (act|activity):continue
            u=dd[:]
            for j in (1,2,4):
                if j&act:u[j]=dims[j]-1
            groups=[j for j in (1,2,4) if j&(act|activity)]
            for j in flags+([act] if t in (1,2,3,5) else []):
                hit=[g for g in groups if g&j]
                if hit:groups=[g for g in groups if g not in hit]+[sum(hit)]
            codim=len(groups)-(t==4 and len(groups)>1)
            h=r-codim
            d=u[1]+u[2]+u[4]-u[3]-u[5]-u[6]+u[7]-h
            z=[0]*9;z[8]=d
            for j in (7,6,5,3,4,2,1):
                z[j]=u[j]-sum(z[i] for i in range(1,8) if i!=j and i&j==j)-(d if j in (1,2,4) else 0)
            assert min(z)>=0
            out[tuple(z)]+=mult*wt
    assert sum(out.values())==q**r-1
    assert all(v%(q-1)==0 for v in out.values())
    return {k:v//(q-1) for k,v in out.items()}
@C(None)
def term(d,z):
    return [(-1)**(d-1+i)*comb(d-z-i,i) for i in range((d-z)//2+1)]
@C(None)
def gam(n,q):
    r=rank(n)
    if not r:return (1,),(1,)
    A=[[0]*(k//2+1) for k in range(r)]
    cnt={n:1}
    for l in range(r-1,-1,-1):
        down=Counter()
        for u,v in cnt.items():
            a=l+1-rank(u); f=q**a
            if a:down[u]+=v*((f-1)//(q-1))
            for w,c in hyp(u,q).items():down[w]+=v*f*c
        denom=(q**(r-l)-1)//(q-1)
        assert all(v%denom==0 for v in down.values())
        cnt={u:v//denom for u,v in down.items()}
        for u,v in cnt.items():
            if rank(u)==l:
                for j,h in enumerate(gam(u,q)[1]):A[l][j]+=v*h
    out=[]
    for z in (1,0):
        g=[0]*((r-z)//2+1)
        for k,a in enumerate(A):
            for i,v in enumerate(term(r-k,z)):
                for j,u in enumerate(a):g[i+j]+=u*v
        out.append(tuple(g))
    return tuple(out)
def quality(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    roots=sorted(np.roots([float(v/g[0]) for v in reversed(g)]),key=abs)
    if any(abs(z.imag)>1e-5*abs(z) for z in roots):
        f=sp.Poly.from_list(list(g[::-1]),sp.Symbol('x'))
        if sum(k for _,k in f.intervals())<f.degree():return -1
    return min((abs(b)-abs(a))/(abs(a)+abs(b)) for a,b in zip(roots,roots[1:]))
random.seed(554); start=time.monotonic();i=0;worst=(1,None)
while i<15000 and time.monotonic()-start<180:
    r=random.randrange(5,10);q=random.choice([2,4,101,65537])
    n=[0]*9
    while rank(n)<r:
        j=random.randrange(1,9)
        if j==8 and rank(n)==r-1:continue
        n[j]+=1
    n=tuple(n);g=gam(n,q)[0];v=quality(g)
    if v<worst[0]:worst=v,(n,q,g)
    if v<0:break
    i+=1
print(i,worst)
```
