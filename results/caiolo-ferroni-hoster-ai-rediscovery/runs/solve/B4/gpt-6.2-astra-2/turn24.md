```python
from math import comb, prod
from functools import lru_cache
from collections import Counter
import random,time
C=lru_cache(None)
@C
def partitions(s):
    if not s:return ((),)
    b=s&-s;t=s-b;out=[]
    while True:
        out.extend(((b|t),)+p for p in partitions(s-b-t))
        if not t:break
        t=(t-1)&(s-b)
    return tuple(out)
def comps(s,edges):
    parts=[1<<i for i in range(s.bit_length()) if s>>i&1]
    for e in edges:
        p=[u for u in parts if u&e]
        if len(p)==2:
            parts.remove(p[0]);parts.remove(p[1]);parts.append(p[0]|p[1])
    return tuple(parts)
@C
def graphs(s):
    return tuple((1<<i)|(1<<j) for i in range(s.bit_length()) if s>>i&1 for j in range(i) if s>>j&1)

# In C^n include all coordinate vectors. For each pair i,j take the
# vectors e_i-z e_j for either all Qth roots of unity, the subgroup
# of mth roots of unity, or none (m divides Q).
def study(n,m,Q,large,small):
    @C
    def balanced(s):
        cnt=Counter()
        for p in partitions(s):
            k=len(p)
            if k>Q//m:continue
            z=prod(Q//m-i for i in range(1,k))*m**(s.bit_count()-1)
            E=tuple(e for e in graphs(s) if e in large or (e in small and any(e&b==e for b in p)))
            if len(comps(s,E))==1:cnt[E]+=z
        return tuple(cnt.items())
    # A flat specifies its zero-coordinate block and independent
    # connected balanced blocks. Each latter restriction is graphic.
    @C
    def lowers(s):
        out=Counter();t=s
        while True:
            for p in partitions(s-t):
                def rec(j,E,v):
                    if j==len(p):
                        out[t,tuple(sorted(E))]+=v;return
                    for a,z in balanced(p[j]):rec(j+1,E+a,v*z)
                rec(0,(),1)
            if not t:break
            t=(t-1)&s
        return tuple((t,E,z) for (t,E),z in out.items())
    @C
    def gflat(E):
        s=0
        for e in E:s|=e
        out=[]
        for p in partitions(s):
            U=tuple(e for e in E if any(e&b==e for b in p))
            if len(comps(s,U))==len(p):out.append((s.bit_count()-len(p),U))
        return out
    @C
    def poly(s,E,r):
        if not r:return (1,),(1,)
        acc=[0]*(r+2);end=[0]*(r+1)
        for t,V,z in lowers(s):
            S=0
            for e in V:S|=e
            i=t.bit_count()+S.bit_count()-len(comps(S,V))
            if i>=r:continue
            for j,W in gflat(E):
                d=r-i-j
                if d<=0:continue
                c=(-1)**(d-1)*z
                for l,v in enumerate(poly(t,tuple(sorted(V+W)),i+j)[0]):
                    e=c*v;acc[l]+=e;acc[l+d+1]-=e;end[l+d]+=e
        for l in range(1,r+1):acc[l]+=acc[l-1]
        f=tuple(acc[:-1]);h=tuple(x-z for x,z in zip(f,end))
        assert not h[-1] and h[:-1]==h[-2::-1]
        return f,h[:-1]
    out=[poly((1<<n)-1,(),t)[1] for t in range(5,n+1)]
    for f in (balanced,lowers,gflat,poly):f.cache_clear()
    return out
rng=random.Random(3107);start=time.monotonic();cnt=0;best=(2,None)
for it in range(10000):
    n=rng.choice([5,6,6,7]);m=rng.choice([1,2,7,256,2**20]);Q=m*rng.choice([2,5,256,2**20])
    large=set();small=set()
    for e in graphs((1<<n)-1):
        a=rng.randrange(5)
        if a<2:large.add(e)
        if 2<=a<4:small.add(e)
    for h in study(n,m,Q,large,small):
        d=len(h)-1;g=[]
        for i in range(d//2+1):
            g.append(h[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
        a,b,c=g[:3]
        if len(g)==3:D=b*b-4*a*c;den=b*b
        else:
            t=g[3];D=b*b*c*c-4*a*c**3-4*t*b**3-27*a*a*t*t+18*a*b*c*t;den=b*b*c*c
        cnt+=1
        if D<0:print("FOUND",n,m,Q,large,small,h,g,D,flush=True);quit()
        if D/den<best[0]:best=D/den,(n,m,Q,large,small,len(h))
    if time.monotonic()-start>200:break
print("Exact discriminant checks:",cnt,"closest:",best)
```
