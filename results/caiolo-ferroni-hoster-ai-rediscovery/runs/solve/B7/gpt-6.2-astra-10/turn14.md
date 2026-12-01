```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
from sympy import Poly, symbols
x=symbols('x')

@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Inside a Q-field s-space whose intersection with the small-field
# vectors has small-field dimension u, count t-spaces of rational rank v.
@lru_cache(None)
def sub(s,u,t,v,q,big):
    return Q(u,v,q)*sum((-1)**i*q**(i*(i-1)//2)*Q(u-v,i,q)*Q(s-v-i,t-v-i,big)
                          for i in range(min(t-v,u-v)+1))
def base(kind,r,n):
    A=[]
    for i in range(r+1):
        if kind=='P':D={j:Q(i,j,n) for j in range(i)}
        elif kind=='A':D=({0:1}|{j:n**(i-j)*Q(i-1,j-1,n) for j in range(1,i)}) if i else {}
        else:D={j:comb(n if i==r else i,j) for j in range(i)}
        A.append((i,D))
    return A
def prod(A,B):
    return [(r+s,{u*len(B)+v:a*b for u,a in (D|{i:1}).items() for v,b in (E|{j:1}).items() if (u,v)!=(i,j)})
            for i,(r,D) in enumerate(A) for j,(s,E) in enumerate(B)]
def trunc(A,r):
    if r>=A[-1][0]:return A
    I=[i for i,(s,_) in enumerate(A) if s<r]+[len(A)-1]
    ids={i:j for j,i in enumerate(I)}
    return [(min(A[i][0],r), {ids[k]:v for k,v in A[i][1].items() if k in ids}) for i in I]
def densevertex(B,k,q,e):
    # All PG(k-1,q**e) vertex points, but the fibers above each
    # point of the q-represented B contain only its q**k rational lifts.
    big=q**e
    V=[(s,u) for s in range(k+1) for u in range(s+1) if sub(k,k,s,u,q,big)]
    lower={}
    for s,u in V:
        D={}
        for t,v in V:
            if t<=s and v<=u:
                n=sub(s,u,t,v,q,big)
                if n:D[t,v]=n
        assert sum(n for (t,v),n in D.items() if t==s//2)==Q(s,s//2,big)
        lower[s,u]=D
    ids={};C=[]
    for i,(r,D) in enumerate(B):
        for s,u in V:
            dd={}
            for j,m in (D|{i:1}).items():
                for (t,v),a in lower[s,u].items():
                    if (i,s,u)!=(j,t,v):
                        dd[ids[j,t,v]]=m*a*q**((u-v)*B[j][0])
            ids[i,s,u]=len(C);C.append((r+s,dd))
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
        rr=sorted(-float(v.real)*exp(z) for v in rr);ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*n**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
    p=Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,0.
print('same-field case:',calc(densevertex(base('P',4,4),3,4,1))==calc(base('P',7,4)),flush=True)
rng=random.Random(938431);best=(1,None);ntest=0
for _ in range(1500):
    q=rng.choice([2,4,16,256]); e=rng.choice([2,3,4,6,8])
    def geom(d):
        kind=rng.choice('PPAU')
        n=rng.choice([z for z in [2,4,16,256] if z<=q]) if kind!='U' else rng.randint(d,max(d,q+1))
        return (kind,d,n),base(kind,d,n)
    k=rng.randint(2,7);desc,B=geom(rng.randint(2,8));desc=[desc]
    if rng.random()<.30:
        v,C=geom(rng.randint(1,4));B=prod(B,C);desc.append(('prod',v))
    A=densevertex(B,k,q,e)
    r=rng.randint(5,max(5,A[-1][0])) if rng.random()<.5 else A[-1][0]
    A=trunc(A,r)
    if A[-1][0]<5:continue
    h,g=calc(A);ok,gap=test(g);ntest+=1
    if not ok:print("HIT: base, vertex dimension, small field, extension degree, truncation",desc,k,q,e,r,h,g);break
    if gap<best[0]:best=(gap,(desc,k,q,e,r))
else:print(ntest,"exact checks for large-subfield-vertex constructions passed; closest",best)
```
