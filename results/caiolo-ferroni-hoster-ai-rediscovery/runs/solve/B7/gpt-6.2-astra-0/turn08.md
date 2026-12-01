```python
# Free products (the Crapo--Schmitt operation), interspersed with truncations.
from functools import lru_cache as memo
from math import comb,log,exp
from collections import Counter
import sympy as sp, numpy as np, random, time
C=memo(None)
rk=[0];sub=[()];size=[0];idx={():0}
def node(c):
    k=tuple(sorted((i,int(n)) for i,n in c.items() if n))
    if k not in idx:
        idx[k]=len(rk);r=max(rk[i] for i,n in k)+1;rk.append(r);sub.append(k)
        size.append(sum(n for i,n in k if rk[i]==1) if r>1 else 1)
    return idx[k]
def terms(a):return sub[a]+((a,1),)
@C
def G(n,j,q):
    if j in (0,n):return 1
    return G(n-1,j-1,q)+q**j*G(n-1,j,q)
@C
def PG(r,q,aff=False):
    return node({PG(j,q,aff):(q**(r-j)*G(r-1,j-1,q) if j and aff else G(r,j,q)) for j in range(r)}) if r else 0
@C
def U(r,n):
    if r==0:return 0
    return node({PG(j,1):comb(n,j) for j in range(r)})
@C
def addfree(a,m):
    if not m:return a
    if not a:return PG(m,1)
    c=Counter()
    for i,n in terms(a):
        for j in range(m+1):
            if (i,j)!=(a,m):c[addfree(i,j)]+=n*comb(m,j)
    return node(c)
@C
def span(a,m):
    if m<rk[a] or m>size[a]:return 0
    return comb(size[a],m)-sum(n*span(i,m) for i,n in sub[a] if rk[i]>=1 or not m)
@C
def nsets(b,m,k):
    return sum(n*span(i,m) for i,n in terms(b) if m-k<rk[i]<=m)
@C
def freeprod(a,b):
    if not a:return b
    if not b:return a
    A,B=rk[a],rk[b];c=Counter()
    for i,n in sub[a]:
        k=A-rk[i]
        for m in range(min(B+k-1,size[b])+1):
            u=nsets(b,m,k)
            if u:c[addfree(i,m)]+=n*u
    for j,n in sub[b]:c[freeprod(a,j)]+=n
    return node(c)
@C
def trunc(a,r):
    return node({i:n for i,n in sub[a] if rk[i]<r}) if rk[a]>r else a
@C
def FH(a):
    if not a:return (1,),(1,)
    r=rk[a];diff=[0]*(r+2);h=[0]*(r+1)
    for i,n in sub[a]:
        d=r-rk[i];n*=(-1)**d
        for j,b in enumerate(FH(i)[0]):
            v=n*b;diff[j]-=v;diff[j+d+1]+=v;h[j+d]+=v
    f=[];v=0
    for b in diff[:-1]:
        v+=b;f.append(v)
    h=[a+b for a,b in zip(h,f)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(f),tuple(h[:-1])
def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return g
def check(g):
    n=len(g)-1;L=[log(v) for v in g];s=(L[0]-L[-1])/n;L=[v+s*i for i,v in enumerate(L)]
    roots=np.roots([exp(v-max(L)) for v in reversed(L)])
    z=sorted(abs(i) for i in roots);ratio=min(b/a for a,b in zip(z,z[1:]))
    if max(abs(j.imag)/(abs(j)+1e-100) for j in roots)>1e-8:
        p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
        if any(f.count_roots(-sp.oo,0)<f.degree() for f,e in p.sqf_list()[1]):return -1
    return ratio
rng=random.Random(38455);best={};start=time.monotonic()
def component(r):
    q=rng.choice([2,4,11,128,2**16])
    t=rng.randrange(3)
    if t<2:return PG(r,q,bool(t)),('PA'[t],r,q)
    n=rng.choice([r,r+1,r+5,r*4,r*100,10**6])
    return U(r,n),('U',r,n)
for trial in range(25000):
    r=rng.randint(5,16);a,desc=component(rng.randint(1,r-2))
    for j in range(rng.choice([1,1,2,3])):
        b,bd=component(rng.randint(1,max(1,r-rk[a]+1)))
        if rng.randrange(2):a,desc=freeprod(a,b),('box',desc,bd)
        else:a,desc=freeprod(b,a),('box',bd,desc)
        if rk[a]>=5 and rng.randrange(3)!=0:
            s=rng.randint(max(5,rk[a]-4),rk[a])
            a,desc=trunc(a,s),('T',s,desc)
    if rk[a]>=5:
        g=gamma(FH(a)[1]);v=check(g)
        if v<best.get(rk[a],(1e99,))[0]:best[rk[a]]=v,desc
        if v<0:
            print("FOUND",desc,"H",FH(a)[1],"gamma",g,flush=True);break
    if time.monotonic()-start>160 or len(rk)>160000:break
print("trials, states, seconds",trial+1,len(rk),round(time.monotonic()-start,1))
print(sorted(best.items()))
```
