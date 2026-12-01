```python
from math import comb,log,exp
from itertools import combinations_with_replacement
from functools import lru_cache
import random,time,numpy as np
import sympy as sp

# A projective geometry PG(R-1,q), plus groups of generic points in
# specified nested coordinate subspaces, followed by rank truncation.
# Work over a transcendental extension of GF(q) for the generic points.
C=lru_cache(None)
@C
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def study(q,groups,R,ts):
    @C
    def layer(r,gs,cap):
        # Output (rank of base flat X, groups contained in X, free
        # points outside X, multiplicity), for ranks up through cap.
        from collections import Counter
        out=Counter()
        dims=tuple(s for s,n in gs)+(r,)
        def rec(pos,prev,x,inter,z):
            if pos<len(dims):
                s=dims[pos];gap=s-prev
                for a in range(min(gap,cap-x)+1):
                    rec(pos+1,s,x+a,inter+(x+a,),z*gb(gap,a,q)*q**((prev-x)*a))
                return
            sat=tuple((s,n) for j,(s,n) in enumerate(gs) if s==inter[j])
            A=[1]
            for j,(s,n) in enumerate(gs):
                d=s-inter[j]
                if not d:continue
                B=[0]*min(d,cap-x+1)
                for k,v in enumerate(A):
                    for y in range(min(n,len(B)-k-1)+1):
                        B[k+y]+=v*comb(n,y)
                A=B
            for y,v in enumerate(A):
                if v:out[x,sat,y]+=z*v
        rec(0,0,0,(),1)
        return tuple((x,s,y,z) for (x,s,y),z in out.items())
    @C
    def poly(r,gs,b,t):
        if not t:return (1,),(1,)
        acc=[0]*(t+2);end=[0]*(t+1)
        for x,s,y,z in layer(r,gs,t-1):
            for j in range(min(b,t-1-x-y)+1):
                i=x+y+j;d=t-i;c=z*comb(b,j)*(-1)**(d-1)
                for l,v in enumerate(poly(x,s,y+j,i)[0]):
                    acc[l]+=c*v;acc[l+d+1]-=c*v;end[l+d]+=c*v
        for j in range(1,t+1):acc[j]+=acc[j-1]
        f=tuple(acc[:-1]);h=tuple(x-z for x,z in zip(f,end))
        assert not h[-1] and h[:-1]==h[-2::-1] and f==f[::-1]
        return f,h[:-1]
    result=[poly(R,groups,0,t)[1] for t in ts]
    poly.cache_clear();layer.cache_clear()
    return result
def test(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    k=len(g)-1
    if k==2:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
rng=random.Random(631);start=time.monotonic();best=(2,None);count=0
for it in range(50000):
    r=rng.randint(5,11);q=rng.choice([2,4,13,257,2**20])
    gs=tuple((s,rng.choice([1,2,7,q,q**rng.randint(2,7),10**9])) for s in
             sorted(rng.sample(range(2,r+1),rng.randint(1,min(4,r-1)))))
    ts=range(5,r+1)
    for t,h in zip(ts,study(q,gs,r,ts)):
        z=test(h);count+=1
        if z<best[0]:best=z,(r,q,gs,t)
        if z<0:print("FOUND",best,h,flush=True);quit()
    if it%20==0 and time.monotonic()-start>210:break
print("Certified real:",count,"closest:",best)
```
