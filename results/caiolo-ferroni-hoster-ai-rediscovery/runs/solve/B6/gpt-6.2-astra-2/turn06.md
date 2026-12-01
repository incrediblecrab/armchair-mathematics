```python
from math import comb
from fractions import Fraction
import numpy as np
from random import Random

def uni(r,n):
    return [(j,{i:comb(n if j==r else j,i) for i in range(j)}) for j in range(r+1)]

def cone(A,q,aff=False,cut=None):
    R=A[-1][0]+1
    if cut is None:cut=R
    T=sorted(((i,k) for i,(j,_) in enumerate(A) for k in (0,1) if j+k<cut and not(aff and i==0 and k)),key=lambda t:A[t[0]][0]+t[1])+[(len(A)-1,1)]
    ids={t:k for k,t in enumerate(T)}
    B=[]
    for u,(i,k) in enumerate(T):
        z={ids[j,l]:n*q**((k-l)*A[j][0]) for j,n in (A[i][1]|{i:1}).items() for l in range(k+1) if (j,l) in ids and ids[j,l]<u}
        B.append((min(cut,A[i][0]+k),z))
    return B

def gamma(A):
    B=[]; H=[]; wrong=0
    for i,(r,z) in enumerate(A):
        m={i:1}
        for j,n in z.items():
            for a,b in B[j].items():m[a]=m.get(a,0)-n*b
        B.append(m)
        wrong+=sum(1 for j,b in m.items() if b*(-1)**(r-A[j][0])<0)
        if not r:H.append([1]);continue
        h=[abs(m[0])]+[0]*(r-1)
        for j,b in m.items():
            d=r-A[j][0]
            if d<2:continue
            for k,c in enumerate(H[j]):
                for e in range(1,d):h[k+e]+=abs(b)*c
        H.append(h)
    assert h==h[::-1]
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g,wrong

def margin(g):
    a=[float(Fraction(c*g[0]**(i-1),g[1]**i)) if i else 1 for i,c in enumerate(g)]
    roots=sorted(np.roots(a[::-1]),key=lambda v:v.real)
    if max(abs(x.imag/x.real) for x in roots)>1e-6:return -float(max(abs(x.imag/x.real) for x in roots))
    return float(min(abs((x-y)/(x+y)) for x,y in zip(roots,roots[1:])))

def case(r,n,pars):
    A=uni(r,n)
    for e,aff,delta in pars:
        A=cone(A,2**e,aff,A[-1][0]+delta)
    g,w=gamma(A)
    return margin(g),w,[round(float(Fraction(x,g[0])),7) for x in g]

flags=[(1,1),(1,0),(0,1),(0,1),(1,0),(0,1)]
for es in ([4,64,8,64,64,64],[4]*6,[8]*6,[16]*6,[64]*6,[4,8,16,16,32,64],[4,4,8,8,8,16]):
    print(es,case(7,16,[(e,*p) for e,p in zip(es,flags)]))

rng=Random(705)
best={};neg=[]
for rep in range(420):
    r=rng.randint(3,8); n=rng.choice([r,r+1,15,20])
    e=rng.choice([4,8,16]);pars=[]
    for t in range(rng.randint(3,6)):
        aff=rng.randrange(2);delta=rng.choice([0,1,1,1])
        if t and (not pars[-1][-1] or rng.random()<.25):e*=2
        pars.append((e,aff,delta))
    if r+sum(p[2] for p in pars)<5:continue
    z,w,rat=case(r,n,pars)
    if z<0:
        k=(max(p[0] for p in pars),r+sum(p[2] for p in pars),len(pars))
        neg.append((k,z,r,n,pars,rat))
        if len(neg)<=3:print('nested candidate',neg[-1],flush=True)
    if z<best.get('z',1):best=dict(z=z,r=r,n=n,pars=pars,w=w)
print('best',best,'simplest',min(neg) if neg else None)
```
