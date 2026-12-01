```python
from functools import lru_cache as memo
from collections import Counter
from math import comb, log, exp
from random import Random
import numpy as np
import sympy as sp

# A projective lift of a represented point set: take all lifts of its points
# through a c-dimensional kernel, with either all or none of the kernel
# points. If kernel points are omitted, a nonzero lifted flat still spans
# its intersection with the kernel (by differences of lifts).
@memo(None)
def gb(n,k,q):
    return 1 if k==0 or k==n else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def U(r,n): return () if not r else ('u',r,n if r>1 else 1)
def rk(z): return z[1] if z else 0
def cone(z,c,q,full):
    if not c: return z
    if not z and not full: return ()
    if not z and c==1: return U(1,1)
    if z==U(1,1) and full: return cone((),c+1,q,1)
    return ('q',c+rk(z),q,z,full)
def join(a,b):
    if not a or not b: return a or b
    if a[0]==b[0]=='u' and a[1]==a[2] and b[1]==b[2]: return U(rk(a)+rk(b),rk(a)+rk(b))
    return ('d',rk(a)+rk(b),*sorted((a,b)))
def cut(z,r):
    if rk(z)<=r:return z
    if r<2:return U(r,r)
    if z[0]=='u':return U(r,z[2])
    return ('t',r,z[2] if z[0]=='t' else z)
@memo(None)
def flats(z):
    if not z: return {():1}
    t,r=z[:2]; out=Counter()
    if t=='u':
        for i in range(r): out[U(i,i)]=comb(z[2],i)
    if t=='q':
        q,base,full=z[2:]; c=r-rk(base)
        for f,n in flats(base).items():
            for h in range(c+1):
                if not full and not f and h: continue
                out[cone(f,h,q,full)]+=n*gb(c,h,q)*q**((c-h)*rk(f))
    if t=='d':
        for a,i in flats(z[2]).items():
            for b,j in flats(z[3]).items(): out[join(a,b)]+=i*j
    if t=='t':
        for a,i in flats(z[2]).items():
            if rk(a)<r:out[a]=i
    out[z]=1
    return dict(out)
@memo(None)
def convolve(g,d,aug):
    n=d-1+aug; out=[0]*(n//2+len(g))
    for j in range(n//2+1):
        m=(-1)**(d+1+j)*comb(n-j,j)
        for i,b in enumerate(g):out[i+j]+=b*m
    return tuple(out)
@memo(None)
def gamma(z,aug):
    r=rk(z)
    if not r:return (1,)
    out=[0]*((r-1+aug)//2+1)
    for a,n in flats(z).items():
        if rk(a)>=r:continue
        for i,v in enumerate(convolve(gamma(a,1),r-rk(a),aug)):out[i]+=v*n
    return tuple(out)
def quality(g):
    k=len(g)-1
    if k<2:return 99
    if k==2 and g[1]**2<4*g[0]*g[2]:return -1
    if min(g)<=0:return -2
    u=(log(g[0])-log(g[-1]))/k
    v=[log(c)+i*u for i,c in enumerate(g)]
    zz=np.roots([exp(w-max(v)) for w in reversed(v)])
    if any(abs(w.imag)>1e-6*abs(w) for w in zz):return -1
    zz=sorted(abs(w) for w in zz)
    return min(log(b/a) for a,b in zip(zz,zz[1:]))
rng=Random(1395); best=(100,None); count=0
for it in range(1600):
    q=rng.choice([2,4,16,256,65536])
    def piece():
        r=rng.randint(1,5)
        return U(r,rng.choice([r,r+1,max(r,min(50,q))]))
    z=piece()
    for j in range(rng.randint(2,7)):
        k=rk(z)
        op=rng.randrange(5)
        if op==0 or k>13: z=cut(z,rng.randint(min(k,max(2,k-4)),k))
        elif op==1:z=join(z,piece())
        else:
            if rng.randrange(3)==0 and q<65536:q=q*q
            z=cone(z,rng.randint(1,4),q,rng.randrange(2))
    if not 5<=rk(z)<=16:continue
    g=gamma(z,0);count+=1
    s=quality(g)
    if s<0:
        t=sp.Symbol('t'); p=sp.Poly.from_list(list(g[::-1]),t)
        if sum(m for _,m in p.intervals())<p.degree():
            print("EXACT NONREAL",z,g,"(field realizability of cone base must be checked)");break
    elif s<best[0]:best=s,z
    if it%20==0: gamma.cache_clear(); flats.cache_clear(); convolve.cache_clear()
else: print("Cone screens:",count,"tightest log gap",best)
```
