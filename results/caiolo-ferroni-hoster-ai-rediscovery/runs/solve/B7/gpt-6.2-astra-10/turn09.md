```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
from sympy import Poly, symbols
x=symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Operations on lower-flat type tables. C/D are full projective fibers
# over the points of the input, with/without points of the cone vertex.
def base(r,n):
    return [(i,{j:comb(i if i<r else n,j) for j in range(i)}) for i in range(r+1)]
def trunc(A,r):
    if r>=A[-1][0]:return A
    I=[i for i,(s,_) in enumerate(A) if s<r]+[len(A)-1]
    ids={i:j for j,i in enumerate(I)}
    return [(min(A[i][0],r),{ids[k]:v for k,v in A[i][1].items() if k in ids}) for i in I]
def combine(A,B):
    C=[]
    n=len(B)
    for i,(r,D) in enumerate(A):
        for j,(s,E) in enumerate(B):
            C.append((r+s,{u*n+v:a*b for u,a in (D|{i:1}).items() for v,b in (E|{j:1}).items() if (u,v)!=(i,j)}))
    return C
def cone(A,k,q,vertex):
    ids={};C=[]
    for i,(r,D) in enumerate(A):
        for w in range(k+1):
            if not (vertex or r or not w):continue
            cnt={}
            for j,m in (D|{i:1}).items():
                for u in range(w+1):
                    if (j,u) in ids:cnt[ids[j,u]]=m*Q(w,u,q)*q**((w-u)*A[j][0])
            ids[i,w]=len(C);C.append((r+w,cnt))
    return C
def calc(A):
    fs=[]
    for i,(r,D) in enumerate(A):
        if not r:fs.append([1]);continue
        f=[0]*(r+1);h=[0]*(r+1)
        for k,m in D.items():
            d=r-A[k][0];m*=(-1)**d
            for j,c in enumerate(fs[k]):
                z=m*c;f[j]-=z
                if j+d+1<=r:f[j+d+1]+=z
                if i==len(A)-1:h[j+d]+=z
        for j in range(r):f[j+1]+=f[j]
        fs.append(f)
    h=[a+b for a,b in zip(f,h)][:-1]
    d=r-1;p=h[:];g=[]
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    assert not any(p) and min(g)>0
    return h,g
def test(g):
    d=len(g)-1
    if d<2:return True,1.
    z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if all(v.imag==0 and v.real<0 for v in rr):
        rr=sorted(-float(v.real)*exp(z) for v in rr)
        ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*n**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
    p=Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,0.
rng=random.Random(826401);best=(1,None);ntest=0
for _ in range(2200):
    d=rng.randint(1,7); n=d+rng.choice([0,2,9,100,10**6])
    A=base(d,n);desc=[('U',d,n)]
    for j in range(rng.randint(2,6)):
        op=rng.choice('CCCDDSST')
        if op=='T' or len(A)>150 or A[-1][0]>=15:
            r=rng.randint(3,max(3,A[-1][0]-1));A=trunc(A,r);desc.append(('T',r))
        elif op=='S':
            k=rng.randint(1,5);n=k+rng.choice([1,20,10**4])
            A=combine(A,base(k,n));desc.append(('S',k,n))
        else:
            k=rng.randint(1,5);q=rng.choice([2,4,16,256,2**16])
            A=cone(A,k,q,op=='C');desc.append((op,k,q))
    if A[-1][0]<5:continue
    h,g=calc(A);ok,gap=test(g);ntest+=1
    if not ok:
        print("CANDIDATE (check field representability)",desc,h,g);break
    if gap<best[0]:best=(gap,(desc,g))
else:print(ntest,"passed. Closest relative root gap:",best)
```
