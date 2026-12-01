```python
from pathlib import Path
src = r'''
from math import comb
from functools import lru_cache

# Row i of Z counts flats of each type below one flat of type i, including itself.
def pmd(rows):
    return tuple(range(len(rows))),tuple({j:a for j,a in enumerate(row) if a} for row in rows)

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def projective(r,q):
    return pmd([[gauss(i,j,q) for j in range(i+1)] for i in range(r+1)])

def affine(r,q):
    return pmd([[1]+[q**(i-j)*gauss(i-1,j-1,q) for j in range(1,i+1)]
                for i in range(r+1)])

def uniform(r,n):
    if not r: return pmd([[1]])
    return pmd([[comb(i,j) for j in range(i+1)] for i in range(r)]+
               [[comb(n,j) for j in range(r)]+[1]])

def trunc(A,k):
    rs,z=A
    if k==rs[-1]: return A
    if not k: return uniform(0,0)
    ids=[i for i in range(len(rs)) if rs[i]<k]+[len(rs)-1]
    ix={a:b for b,a in enumerate(ids)}
    return tuple(rs[i] for i in ids[:-1])+(k,),tuple(
        {ix[j]:v for j,v in z[i].items() if j in ix} for i in ids)

def prod(A,B,rank=None):
    a,z=A; b,w=B; top=(len(a)-1,len(b)-1)
    if rank is None: rank=a[-1]+b[-1]
    ids=[(i,j) for i in range(len(a)) for j in range(len(b)) if a[i]+b[j]<rank]+[top]
    ix={p:k for k,p in enumerate(ids)}
    return tuple(a[i]+b[j] for i,j in ids[:-1])+(rank,),tuple(
        {ix[s,t]:v*u for s,v in z[i].items() for t,u in w[j].items() if (s,t) in ix}
        for i,j in ids)

def dual(A):
    rs,z=A
    mob=[]; H=[]
    for i,row in enumerate(z):
        m={i:1}
        for j,c in row.items():
            if j==i: continue
            for k,v in mob[j].items(): m[k]=m.get(k,0)-c*v
        mob.append(m)
        h=[abs(m.get(0,0))]+[0]*max(rs[i]-1,0)
        for j,v in m.items():
            d=rs[i]-rs[j]
            if d<2 or not v: continue
            assert (-1)**d*v>0
            for k,u in enumerate(H[j]):
                for t in range(1,d): h[k+t]+=abs(v)*u
        H.append(h)
    h=H[-1]
    assert h==h[::-1]
    g=[]
    for i in range((len(h)+1)//2):
        g.append(h[i]-sum(c*comb(len(h)-1-2*j,i-j) for j,c in enumerate(g)))
    return h,g

def certify(g):
    import sympy as sp
    x=sp.Symbol("x")
    p=sp.Poly.from_list(list(reversed(g)),x)
    return [(f.degree(),m,f.count_roots(-sp.oo,0)) for f,m in p.sqf_list()[1]]

def score(g):
    import numpy as np
    from math import log,exp
    if len(g)<3: return 0.,float('inf')
    scale=(log(g[0])-log(g[-1]))/(len(g)-1)
    logs=[log(v)+i*scale for i,v in enumerate(g)]
    roots=np.roots([exp(v-max(logs)) for v in reversed(logs)])
    imag=max(abs(z.imag)/max(abs(z),1e-300) for z in roots)
    mags=sorted(log(abs(z)) for z in roots)
    return imag,min(v-u for u,v in zip(mags,mags[1:]))
'''
Path("cfh_dual_search.py").write_text(src)
from cfh_dual_search import *
print("U(3,4) and Boolean rank 6:",dual(uniform(3,4)),dual(uniform(6,6)))
import random
rng=random.Random(713)
def randmat(r):
    n=rng.choice([r,r+1,2*r,10*r,1000*r])
    q=rng.choice([2,3,7,101,1009])
    return rng.choice([lambda:uniform(r,n),lambda:trunc(projective(r+rng.randrange(3),q),r),
                       lambda:trunc(affine(r+rng.randrange(3),q),r)])()
best=(1e10,None); done=0
for it in range(900):
    a,b=rng.randint(2,9),rng.randint(2,9)
    k=rng.randint(5,a+b) if a+b>=5 else a+b
    A=prod(randmat(a),randmat(b),k)
    if rng.random()<0.45:
        c=rng.randint(1,5)
        A=prod(A,randmat(c),rng.randint(k,k+c))
    h,g=dual(A); im,gap=score(g); done+=1
    if gap<best[0]: best=gap,(A[0][-1],g)
    if im>1e-6:
        cert=certify(g)
        if any(d!=n for d,m,n in cert):
            print("FOUND",it,h,g,cert,repr(A)); break
else:
    print("Products/truncations screened:",done,"; closest gamma-root log spacing:",best)
```
