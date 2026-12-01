```python
# Polar-space point matroids. Quadratic forms give several fundamentally
# different line/plane types in one geometry, unlike rank-uniform examples.
from functools import lru_cache
from math import log,exp
import time, numpy as np, sympy as sp

def polar(r,m,sign,q,mask):
    # Odd finite field. Type (dimension, nonsingular rank, determinant
    # square class). mask selects any union of isotropic/square/nonsquare.
    eta=1 if q%4==1 else -1
    @lru_cache(None)
    def points(k,s):
        if not k:return 0,0,0
        u=q**(k-1)
        if k%2:
            e=eta**(k//2)*s*q**(k//2)
            return (u-1)//(q-1),(u+e)//2,(u-e)//2
        e=eta**(k//2)*s*q**(k//2-1)
        return (u+(q-1)*e-1)//(q-1),(u-e)//2,(u-e)//2
    @lru_cache(None)
    def hyp(tag):
        n,k,s=tag; z,p,b=points(k,s)
        a={}
        if n>k:a[n-1,k,s]=q**k*((q**(n-k)-1)//(q-1))
        if z:a[n-1,k-2,s*eta]=z
        if p:a[n-1,k-1,s]=p
        if b:a[n-1,k-1,-s]=b
        assert sum(a.values())==(q**n-1)//(q-1)
        return a
    @lru_cache(None)
    def count(tag):
        n,k,s=tag; z,p,b=points(k,s); v=q**(n-k)
        return (v*z+(v-1)//(q-1) if mask&1 else 0)+(v*p if mask&2 else 0)+(v*b if mask&4 else 0)
    @lru_cache(None)
    def spanned(tag):
        return all(count(t)<count(tag) for t in hyp(tag))
    @lru_cache(None)
    def sub(tag):
        n=tag[0]; D={tag:1}; ans={}
        for d in range(n,-1,-1):
            ans.update((s,v) for s,v in D.items() if spanned(s))
            if not d:break
            W={}
            for s,v in D.items():
                for t,c in hyp(s).items():W[t]=W.get(t,0)+c*v
            denom=(q**(n-d+1)-1)//(q-1)
            D={t:v//denom for t,v in W.items()}
        return ans
    top=r,m,sign
    if not spanned(top):return
    E=count(top); bits=E.bit_length()*r+2; base=1<<bits
    Q=[1,1]
    for _ in range(2,r+1):Q.append(Q[-1]-base*Q[-2])
    sQ=[(1 if i%2 else -1)*z for i,z in enumerate(Q)]
    F={}; W=[0]*r
    for t,v in sorted(sub(top).items(),key=lambda z:z[0][0]):
        k=t[0]
        if k==r:break
        F[t]=sum(sQ[k-s[0]]*c*F[s] for s,c in sub(t).items() if s!=t) if k else 1
        W[k]+=v*F[t]
    for n in range(5,r+1):
        z=sum((1 if (n-i)%2 else -1)*Q[n-i-1]*w for i,w in enumerate(W[:n]))
        g=[]
        for _ in range((n-1)//2+1):
            g.append(z&(base-1)); z>>=bits
        assert z==0 and min(g)>0
        yield n,g
    hyp.cache_clear(); sub.cache_clear(); points.cache_clear(); spanned.cache_clear(); count.cache_clear()

def certify(g):
    d=len(g)-1; scale=(log(g[0])-log(g[-1]))/d
    a=[log(c)+i*scale for i,c in enumerate(g)]
    roots=sorted(abs(z)*exp(scale) for z in np.roots([exp(v-max(a)) for v in a[::-1]]))
    for j in range(d-1):
        v,w=float((roots[j]*roots[j+1])**.5).as_integer_ratio()
        z=g[-1]; h=1
        for c in g[-2::-1]:
            h*=w; z=-v*z+c*h
        if z*(-1)**(j+1)<=0:break
    else:return True,min((v-u)/v for u,v in zip(roots,roots[1:]))
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
    return sum(m for _,m in p.intervals())==d,0

assert dict(polar(5,5,1,3,7))[5]==dict(polar(5,0,1,3,1))[5]
import random
rng=random.Random(631127); start=time.monotonic(); cnt=done=0; best=(2,None)
while done<5000 and time.monotonic()-start<140:
    r=rng.randint(5,15); m=rng.randint(1,r); s=rng.choice([1,-1]); q=rng.choice([3,5,7,9,13,31,101,1009]); mask=rng.choice([1,2,3,4,5,6])
    for n,g in polar(r,m,s,q,mask):
        ok,sep=certify(g)
        if not ok:
            print("COUNTEREXAMPLE:",r,m,s,q,mask,n,g,flush=True)
            raise SystemExit
        if sep<best[0]:best=(sep,(r,m,s,q,mask,n))
        cnt+=1
    done+=1
print(done,"quadratic restrictions;",cnt,"truncation polynomials certified;",best)
```
