```python
from math import comb
from itertools import product
from functools import lru_cache
import random,time
R=random.Random(3107)
bc=lru_cache(None)(comb)
def study(f,n):
    p=len(n); last=(1<<p)-1; r=f[-1]
    pts=[]
    def subsets(s):
        while s:
            yield s
            s=(s-1)&base
    for s in range(last+1):
        outside=[i for i in range(p) if not s>>i&1]
        bounds=[min(n[i],f[s|1<<i]-f[s]) for i in outside]
        base=last-s
        if not base:
            pts.append((r,tuple(n)));continue
        if min(bounds)<=0:continue
        ds=[(tuple(j for j,i in enumerate(outside) if t>>i&1),f[t|s]-f[s])
            for t in subsets(base) if t.bit_count()>1]
        for x in product(*(range(v) for v in bounds)):
            if any(sum(x[i] for i in js)>=v for js,v in ds):continue
            a=list(n)
            for i,z in zip(outside,x):a[i]=z
            pts.append((f[s]+sum(x),tuple(a)))
    pts.sort()
    # With d=r-1, h_0,h_1,h_2 suffice in ranks five and six.
    # Work in Z[x]/(x^3). Store right augmented dual Chow coefficients.
    layers=[[] for i in range(r+1)]
    for j,b in pts:
        if j==0:
            layers[0].append((b,1,0,0));continue
        A=B=C=0
        for i in range(j):
            d=j-i; X=Y=Z=0
            for a,a0,a1,a2 in layers[i]:
                z=1
                for u,v in zip(a,b):
                    if u>v: z=0; break
                    if 0<u<v:z*=bc(v,u)
                if z:
                    X+=z*a0;Y+=z*a1;Z+=z*a2
            sign=1 if d%2 else -1
            A+=sign*X
            B+=sign*(Y+(X if j<r or d>=2 else 0))
            C+=sign*(Z+(Y if j<r or d>=2 else 0)+(X if d>=2+(j==r) else 0))
        layers[j].append((b,A,B,C))
    g0=A;g1=B-(r-1)*A;g2=C-comb(r-1,2)*A-(r-3)*g1
    assert min(g0,g1,g2)>0,(f,n,(A,B,C))
    return (g1*g1-4*g0*g2)/(g1*g1),(g0,g1,g2)
def linear_rank(vs):
    b={}
    for v in vs:
        while v:
            j=v.bit_length()
            if j not in b:b[j]=v;break
            v^=b[j]
    return len(b)
start=time.monotonic();best=(2,None)
for it in range(50000):
    r=R.choice([5,6]);p=R.choice([3,3,4,4,5])
    amb=r+R.randrange(4)
    generators=[[] for _ in range(p)]
    for j in range(R.randint(amb,2*amb)):
        v=(1<<j if j<amb else R.randrange(1,1<<amb))
        for i in R.sample(range(p),R.choice([1,1,1,2,2,3])):
            generators[i].append(v)
    f=[min(r,linear_rank(v for i in range(p) if s>>i&1 for v in generators[i])) for s in range(1<<p)]
    if f[-1]!=r or min(f[1<<i] for i in range(p))==0:continue
    for z in range(2):
        n=tuple(f[1<<i]+R.choice([0,1,4,17,100,10**3,10**7]) for i in range(p))
        score,g=study(f,n)
        if score<best[0]:best=score,(f,n,g)
        if score<0:print("FOUND",r,p,f,n,g,generators,flush=True);quit()
    if time.monotonic()-start>235:break
print("Iterations:",it+1,"best:",best)
```
