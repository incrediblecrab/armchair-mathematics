```python
from math import comb
from functools import lru_cache
import random, time
import sympy as sp

# Project every point of PG(n-1,q) through a generic block-triangular
# linear map over a transcendental extension. The j-th coordinate block
# maps to the first c[j] output coordinates. This realizes truncations
# along a flag, without a field-size assumption on the truncations.
@lru_cache(None)
def gb(n,k,q):
    k=min(k,n-k)
    if not k:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def study(v,c,q):
    m=len(v)
    # A subspace with profile x has rank sum(x)-delta, where delta is
    # max(0, prefix_sum(x,j)-c[j]). Its closure within a profiled
    # ambient space contains the entire prefix at the last maximizer.
    @lru_cache(None)
    def poly(V):
        dim=sum(V);p=0;delta=0
        for a,b in zip(V,c):
            p+=a;delta=max(delta,p-b)
        r=dim-delta
        if not r:return (1,),(1,)
        acc=[0]*(r+2);end=[0]*(r+1)
        def walk(j,dim0,x,z,pre,slack):
            if j==m:
                i=x-slack
                if i>=r:return
                d=r-i; z*=(-1)**(d-1)
                for k,vv in enumerate(poly(pre)[0]):
                    e=z*vv;acc[k]+=e;acc[k+d+1]-=e;end[k+d]+=e
                return
            # Later ties for the maximum are excluded.
            hi=min(V[j],r-1+slack-x,c[j]+slack-1-x)
            for a in range(hi+1):
                walk(j+1,dim0+V[j],x+a,z*gb(V[j],a,q)*q**((dim0-x)*a),pre+(a,),slack)
        # l=0 is the trivial prefix; larger l contain every dimension
        # of the preceding blocks. Each flat is generated exactly once.
        d=mx=0
        for l in range(m+1):
            if l:
                d+=V[l-1];slack=d-c[l-1]
                if slack<mx:continue
                mx=slack
            walk(l,d,d,1,V[:l],mx)
        for k in range(1,r+1):acc[k]+=acc[k-1]
        f=tuple(acc[:-1]);h=tuple(x-z for x,z in zip(f,end))
        assert not h[-1] and h[:-1]==h[-2::-1] and f==f[::-1]
        return f,h[:-1]
    result=poly(v)[1]
    poly.cache_clear()
    return result

def gamma(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return g
rng=random.Random(8261);start=time.monotonic();best=(2,None);cnt=0
for it in range(50000):
    r=rng.randint(5,9);s=rng.randint(2,min(r,5))
    c=tuple(sorted(rng.sample(range(1,r),s-1))+[r])
    v=tuple(a-b+rng.choice([0,1,1,2,3,6,12,25]) for a,b in zip(c,(0,)+c))
    q=rng.choice([2,4,13,257,2**20]);h=study(v,c,q);g=gamma(h);cnt+=1
    a,b,c1=g[:3]
    if len(g)==3:D=b*b-4*a*c1;den=b*b
    elif len(g)==4:
        d=g[3];D=b*b*c1*c1-4*a*c1**3-4*d*b**3-27*a*a*d*d+18*a*b*c1*d;den=b*b*c1*c1
    else:
        p=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
        D=1 if sum(n for _,n in p.intervals())==len(g)-1 else -1;den=1
    if D<0:
        print("FOUND: q, block sizes, image dimensions, H, gamma:",q,v,c,h,g,flush=True)
        break
    if D/den<best[0]:best=D/den,(q,v,c)
    if it%20==0 and time.monotonic()-start>200:break
print("Exact checks:",cnt,"closest:",best)
```
