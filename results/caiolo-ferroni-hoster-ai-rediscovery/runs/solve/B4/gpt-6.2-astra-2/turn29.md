```python
from math import comb, prod, log, exp
from functools import lru_cache
import random, time
import numpy as np
import sympy as sp

# Actual block packings, not fractional packing bounds. For each packing
# of blocks H with |H cap H'| <= 2s-r, impose |I cap H| <= s on U_{r,n}.
# In ranks i<r at most one block can be saturated by a basis, so the
# changes to the proper-flat inventory (hence H*) add over the blocks.
C=lru_cache(None)
def binom(n,i):return comb(n,i) if 0<=i<=n else 0
@C
def gb(n,k,q):
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def seg(r,inv):
    if not r:return (1,),(1,)
    acc=[0]*(r+2);end=[0]*(r+1)
    for i,f,z in inv:
        d=r-i;c=(-1)**(d-1)*z
        for j,v in enumerate(f):
            v*=c;acc[j]+=v;acc[j+d+1]-=v;end[j+d]+=v
    for j in range(1,r+1):acc[j]+=acc[j-1]
    F=tuple(acc[:-1]);H=tuple(v-w for v,w in zip(F,end))
    assert H[-1]==0 and H[:-1]==H[-2::-1]
    return F,H[:-1]
@C
def boolean(r):
    return seg(r,((i,boolean(i),comb(r,i)) for i in range(r)))[0]
@C
def cut(r,s,h,b):
    # rank-r truncation of U_{s,h} plus b coloops.
    inv=[]
    for i in range(r):
        N=sum(binom(h,a)*binom(b,i-a) for a in range(min(s-1,i)+1))
        if N:inv.append((i,boolean(i),N))
        if 0<=i-s<=b:inv.append((i,cut(i,s,h,i-s)[0],comb(b,i-s)))
    return seg(r,inv)
@C
def gamma(r,s,h,b):
    g=[];H=cut(r,s,h,b)[1]
    for j in range((r+1)//2):
        g.append(H[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)
def test(g):
    k=len(g)-1;a,b,c=g[:3]
    assert min(g)>0
    if k==2:return (b*b-4*a*c)/(b*b)
    if k==3:
        d=g[-1];return (b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d)/(b*b*c*c)
    scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
rng=random.Random(741);best=(2,None);nt=0;start=time.monotonic()
for it in range(120000):
    q=rng.choice([2,3,4,5,7,8,11,13,16,19,23,29,31,37,43,59,127])
    mode=rng.randrange(4)
    if mode<=1:
        a=rng.randint(2,7);d=rng.randrange(1,a)
        if mode==0:n=q**a;h=q**d;j=q**(d-1);N=q**(a-d)*gb(a,d,q)
        else:n=(q**a-1)//(q-1);h=(q**d-1)//(q-1);j=(q**(d-1)-1)//(q-1);N=gb(a,d,q)
        desc=(mode,q,a,d)
    elif mode==2:
        # Graphs of all degree <= j polynomials at h distinct abscissae.
        h=rng.randint(2,q);n=h*q;j=rng.randrange(min(17,h));N=q**(j+1);desc=('RS',q,h,j)
    else:
        # Cyclic shifts of a set: take the exact maximum off-diagonal overlap.
        n=rng.randrange(8,150);h=rng.randrange(3,n-1)
        S=set(rng.sample(range(n),h))
        j=max(len(S&{(i+d)%n for i in S}) for d in range(1,n))
        N=n;desc=('cyclic',n,sorted(S))
    if rng.random()<.2:h,j=n-h,n-2*h+j;desc=('complement',desc)
    if j>=min(20,h-1):continue
    r=rng.randint(max(5,j+2),21)
    lo=max(1,(r+j+1)//2);hi=min(h-1,r-1)
    if lo>hi:continue
    s=rng.randint(lo,hi)
    if n-h<r-s+1:continue
    v=gamma(r,r,n,0);w=gamma(r,s,h,n-h)
    for B in {1,N,max(1,N//2),max(1,N//10)}:
        g=[x+B*(y-x) for x,y in zip(v,w)]
        z=test(g);nt+=1
        if z<best[0]:best=z,(r,n,s,h,B,desc)
        if z<0:
            print("FOUND: r,n,s,h,B,construction,gamma",r,n,s,h,B,desc,g,flush=True)
            raise SystemExit
    if it%100==0:
        if cut.cache_info().currsize>50000:gamma.cache_clear();cut.cache_clear()
        if time.monotonic()-start>200:break
print("Exact root checks on block-packing split matroids:",nt,"closest:",best)
```
