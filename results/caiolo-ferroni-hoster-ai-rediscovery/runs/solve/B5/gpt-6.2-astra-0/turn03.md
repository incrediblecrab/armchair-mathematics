```python
import os, sys, random, math
from pathlib import Path
sys.path.insert(0,os.getcwd())
p=Path("cfh_dual_search.py")
print("Helper persisted:",p.exists(),flush=True)
if not p.exists():
    p.write_text('''
from math import comb
from functools import lru_cache
def pmd(rows):
    return tuple(range(len(rows))),tuple({j:a for j,a in enumerate(row) if a} for row in rows)
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
def projective(r,q):
    return pmd([[gauss(i,j,q) for j in range(i+1)] for i in range(r+1)])
def affine(r,q):
    return pmd([[1]+[q**(i-j)*gauss(i-1,j-1,q) for j in range(1,i+1)] for i in range(r+1)])
def uniform(r,n):
    if not r:return pmd([[1]])
    return pmd([[comb(i,j) for j in range(i+1)] for i in range(r)]+[[comb(n,j) for j in range(r)]+[1]])
def trunc(A,k):
    rs,z=A
    if k==rs[-1]:return A
    if not k:return uniform(0,0)
    ids=[i for i in range(len(rs)) if rs[i]<k]+[len(rs)-1]
    ix={a:b for b,a in enumerate(ids)}
    return tuple(rs[i] for i in ids[:-1])+(k,),tuple({ix[j]:v for j,v in z[i].items() if j in ix} for i in ids)
def prod(A,B,rank=None):
    a,z=A;b,w=B;top=(len(a)-1,len(b)-1)
    if rank is None:rank=a[-1]+b[-1]
    ids=[(i,j) for i in range(len(a)) for j in range(len(b)) if a[i]+b[j]<rank]+[top]
    ix={p:k for k,p in enumerate(ids)}
    return tuple(a[i]+b[j] for i,j in ids[:-1])+(rank,),tuple({ix[s,t]:v*u for s,v in z[i].items() for t,u in w[j].items() if (s,t) in ix} for i,j in ids)
''')
from cfh_dual_search import *
more='''
def hf(A):
    rs,z=A; fs=[]; n=rs[-1]
    if not n:return [1],[1]
    for i,r in enumerate(rs):
        if r==0:fs.append([1]);continue
        # F_i = -sum_{j<i} (-1)^d z_ij (1+x+...+x^d) F_j.
        dif=[0]*(r+2)
        for j,c in z[i].items():
            if j==i:continue
            d=r-rs[j]; c=c if d%2 else -c
            for k,v in enumerate(fs[j]):
                t=c*v; dif[k]+=t;dif[k+d+1]-=t
        from itertools import accumulate
        fs.append(list(accumulate(dif[:-1])))
    h=fs[-1][1:].copy()
    for j,c in z[-1].items():
        if j==len(rs)-1:continue
        if (n-rs[j])%2:c=-c
        for k,v in enumerate(fs[j][1:]):h[k]+=c*v
    assert h==h[::-1]
    g=[]
    for i in range((len(h)+1)//2):
        g.append(h[i]-sum(c*comb(len(h)-1-2*j,i-j) for j,c in enumerate(g)))
    return h,g

def cone(A,q):
    rs,z=A;n=len(rs)
    return (rs+tuple(d+1 for d in rs),
            z+tuple({**{j:c*q**rs[j] for j,c in row.items()},**{n+j:c for j,c in row.items()}} for row in z))

def spacing(g):
    import numpy as np
    from math import log,exp
    if len(g)<3:return 0.,float('inf')
    scale=(log(g[0])-log(g[-1]))/(len(g)-1)
    logs=[log(v)+i*scale for i,v in enumerate(g)]
    roots=np.roots([exp(v-max(logs)) for v in reversed(logs)])
    im=max(abs(z.imag)/max(abs(z),1e-300) for z in roots)
    mags=sorted(log(abs(z)) for z in roots)
    return im,min(v-u for u,v in zip(mags,mags[1:]))

def sturm(g):
    import sympy as sp
    x=sp.Symbol("x"); p=sp.Poly.from_list(g[::-1],x)
    return [(f.degree(),m,f.count_roots(-sp.oo,0)) for f,m in p.sqf_list()[1]]
'''
if 'def hf(A):' not in p.read_text():
    with p.open('a') as f:f.write(more)
exec(more)
print("Sanity checks:",hf(uniform(3,4)),hf(projective(4,2)),flush=True)
rng=random.Random(713)
def randmat(r):
    n=rng.choice([r,r+1,2*r,10*r,1000*r])
    q=rng.choice([2,3,7,101,1009])
    m=rng.randrange(3)
    if not m:return uniform(r,n),('U',r,n)
    s=r+rng.randrange(3)
    return trunc((projective if m==1 else affine)(s,q),r),('PA'[m-1],s,q,r)
best=(1e10,None)
for it in range(1200):
    a,b=rng.randint(2,8),rng.randint(2,8)
    A,na=randmat(a);B,nb=randmat(b)
    k=rng.randint(min(5,a+b),a+b)
    A=prod(A,B,k);name=(na,nb,k)
    if rng.random()<.45:
        c=rng.randint(1,5);C,nc=randmat(c);k=rng.randint(k,k+c)
        A=prod(A,C,k);name=(name,nc,k)
    elif rng.random()<.5:
        q=rng.choice([2,7,101,1009]);A=cone(A,q);name=('cone',name,q)
    h,g=hf(A); im,gap=spacing(g)
    if gap<best[0]:best=(gap,(name,g))
    if im>1e-6 and any(d!=n for d,m,n in sturm(g)):
        print("Candidate",name,h,g,sturm(g));break
else: print("1200 screened (cone cases provisional until representability checked). Closest:",best)
```

