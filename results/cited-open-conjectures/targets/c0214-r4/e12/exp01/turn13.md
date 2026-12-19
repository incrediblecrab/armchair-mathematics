```python
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm
from random import Random
from time import monotonic
import numpy as np

# Cover empty inner cores, not included in the width-16 kernel exhaustion.
# At k=0 the exceptional shifted binomial has transform
# T[binom(u+s-2,s-3)](y)=(1-x^(s-2))/y, with x+y=1.
# Absorb the denominator y into the beta weight. The remaining integrand
# is (1-R)A+RB for R=x^(e-2)*(1-y^(h+1)), now in degree b+1.
@lru_cache(maxsize=2048)
def basis(b,m,j):
    out=[0]*b
    lift=[comb(b-1-m,i) for i in range(b-m)]
    for v in range(m+1):
        a=comb(m+j,m-v)*comb(j+v-1,v)
        for i,c in enumerate(lift,v):
            out[i]+=a*c
    return tuple(out)

def kernels(L):
    b,r=L[0],len(L)
    g=[0]*r
    for i in range(r-2,-1,-1):
        g[i+1]=(-1)**i-sum(comb(L[j]+j-i-2,j-i-1)*g[j]
                            for j in range(i+2,r))
    tail=[0]*b
    for j in range(2,r):
        if g[j]:
            v=basis(b,L[j]-1,j)
            tail=[x+g[j]*y for x,y in zip(tail,v,strict=True)]
    H=[g[1]*comb(b,i)+(tail[i-1] if i else 0) for i in range(b+1)]
    # A=y+(x-y)*(G+y*tail), B=A-G*(x-y)*x^b.
    A=[(comb(b,i-1) if i else 0)+(H[i] if i<=b else 0)
       -(H[i-1] if i else 0) for i in range(b+2)]
    B=A.copy()
    B[0]-=g[1]
    B[1]+=g[1]
    return A,B,g[1]

def beta(a,b):
    return Fraction(1,(a+b+1)*comb(a+b,a))

def slopes(L,e,h):
    b=L[0]
    A,B,G=kernels(L)
    base=sum((c*beta(h+b+1-i,b+e-2+i) for i,c in enumerate(A) if c),Fraction())
    X,Y=b+e+h-2,b+e-2
    delta=h*beta(X,Y)/(X+Y+2)+beta(X,Y+h+1)/(X+Y+h+3)
    return base-G*delta,base

def direct(L,e,h):
    s=L[0]+e
    la=tuple(range(s+h,s,-1))+(s,s-1)+L[2:]
    mu=tuple(range(s+h-2,s-2,-1))
    cells=[(r,j) for r,x in enumerate(la)
           for j in range(r+(mu[r] if r<len(mu) else 0),r+x)]
    pos={p:i for i,p in enumerate(cells)}
    I=[0]
    for i,(r,j) in enumerate(cells):
        req=sum(1<<pos[p] for p in ((r-1,j),(r,j-1)) if p in pos)
        I+=[v|(1<<i) for v in I if v&req==req]
    idx={v:i for i,v in enumerate(I)}
    edges=[]
    for i in range(len(cells)):
        bit=1<<i
        pairs=[(j,idx[v|bit]) for j,v in enumerate(I) if not v&bit and v|bit in idx]
        edges.append(np.asarray(pairs,dtype=np.intp).T)
    n=len(cells)
    den=lcm(*range(1,n+1))
    v=np.zeros(len(I),object)
    v[0]=1
    c=[0]
    for k in range(1,n+1):
        a=v.copy()
        for src,dst in edges:
            a[dst]+=a[src]
        v=a-v
        c.append(int(v[-1]))
    assert c[1]==1 and c[2]+2==len(I) and min(c[1:])>0
    z=Fraction(sum((-1)**(j-1)*(den//j)*c[j] for j in range(1,n+1)),den)
    if z<0:
        print("WITNESS",la,mu,"slope",z,"complete chain vector",c,flush=True)
        raise SystemExit
    return z

start=monotonic()
checked=big=0
for b in range(2,8):
    for mask in range(1<<(b-2)):
        L=(b,b-1)+tuple(i for i in range(b-2,0,-1) if mask>>(i-1)&1)
        for e,h in ((2,2),(2,5),(5,2)) if b<=6 else ((2,7),):
            z,base=slopes(L,e,h)
            actual=direct(L,e,h)
            assert z==actual,(L,e,h,z,actual)
            checked+=1
            big+=b+e+h>14
print("independent empty-core full-chain checks",checked,"width>14",big,flush=True)

def check(L):
    A,B,G=kernels(L)
    if min(A+B)<0 or not max(A+B)>0:
        print("INCONCLUSIVE",L,A,B,G,flush=True)
        raise SystemExit
    assert A[0]==G and B[0]==0
    if len(L)==L[0]:
        b=L[0]
        # A=2^(b-2)*x^(b-1) in homogeneous degree b+1.
        assert A[:3]==[2**(b-2),2**(b-1),2**(b-2)] and not any(A[3:])
    return G

num=0
for b in range(2,17):
    for mask in range(1<<(b-2)):
        L=(b,b-1)+tuple(i for i in range(b-2,0,-1) if mask>>(i-1)&1)
        assert check(L)>0
        num+=1
print("all-length empty-core positive certificates through width 16",num,flush=True)
rng=Random(261112)
for _ in range(2500):
    b=rng.randint(17,100)
    L=(b,b-1)+tuple(sorted(rng.sample(range(1,b-1),rng.randint(0,b-2)),reverse=True))
    assert check(L)>0
print("wider sampled straight cores with all-length positive slope",2500,flush=True)

# For the full staircase, no hole, (e,h)=(2,h), the full/clipped ratio is
# positive but < 1-h*(h+b)/((h+2*b+1)*(h+2*b+2)).
# Unlike the one-part-hole case, no positive uniform relative lower bound
# survives h -> infinity. This is cancellation of actual slopes.
for b,h in ((5,9),(16,80),(32,256)):
    z,base=slopes(tuple(range(b,0,-1)),2,h)
    assert base==2**(b-2)*beta(h+b-1,b)
    upper=1-Fraction(h*(h+b),(h+2*b+1)*(h+2*b+2))
    assert 0<z/base<upper
    print("uncut staircase b,h",b,h,"full/clipped ratio",z/base,flush=True)
b,h=128,2**256
upper=1-Fraction(h*(h+b),(h+2*b+1)*(h+2*b+2))
assert upper < Fraction(1,2**247)
print("uncut staircase b=128,e=2,h=2^256: 0 < full/clipped < 2^-247",
      "seconds",round(monotonic()-start,1),flush=True)
```
