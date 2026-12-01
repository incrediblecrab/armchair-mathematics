```python
from math import comb
from itertools import combinations
from functools import cache
import numpy as np, random, time
rng=random.Random(4342)
start=time.monotonic()
def sub(A):
    B=A
    while True:
        yield B
        if not B:break
        B=(B-1)&A
@cache
def bas(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def search(supports,r,ns):
    k=len(supports); K=(1<<k)-1; N=len(ns)
    U=[0]*(K+1)
    for A in range(1,K+1):U[A]=U[A&(A-1)]|supports[(A&-A).bit_length()-1]
    f=[min(r,x.bit_count()) for x in U]
    r=f[-1]
    if r<5:return
    # Lower flats consist of full groups T and s coloops from remaining groups.
    choose=[[np.array([float(comb(n[j],h)) if h<=n[j] else 0 for n in ns])
              for h in range(r+1)] for j in range(k)]
    @cache
    def flats(A):
        out=[]
        for T in sub(A):
            if T==A:continue
            bits=[j for j in range(k) if (A^T)>>j&1]
            if any(f[T|1<<j]==f[T] for j in bits):continue
            d=f[A]-f[T]; w=[None]*d
            def rec(h,xs,c):
                if h==len(bits):
                    s=sum(xs)
                    if w[s] is None:w[s]=c
                    else:w[s]=w[s]+c
                    return
                j=bits[h]; limit=f[T|1<<j]-f[T]-1
                for B in sub((1<<h)-1):
                    mask=T|1<<j; sx=0
                    for i in range(h):
                        if B>>i&1:mask|=1<<bits[i];sx+=xs[i]
                    limit=min(limit,f[mask]-f[T]-sx-1)
                for x in range(limit+1):rec(h+1,xs+[x],c*choose[j][x] if x else c)
            rec(0,[],1.)
            out.extend((T,s,v) for s,v in enumerate(w) if v is not None)
        return out
    @cache
    def gamma(A,b,e):
        h=f[A]+b
        if h==0:return [1.]
        ans=[0.]*((h-e)//2+1)
        def add(T,s,v):
            d=h-f[T]-s
            for i,c in enumerate(bas(d-e)):
                for j,u in enumerate(gamma(T,s,0)):
                    ans[i+j]=ans[i+j]+(-1)**(d-1)*c*v*u
        for t in range(b):add(A,t,comb(b,t))
        for T,s,v in flats(A):
            for t in range(b+1):add(T,s+t,v*comb(b,t))
        return ans
    g=np.broadcast_arrays(*gamma(K,0,1))
    global best, total
    for ns_i,p in zip(ns,zip(*g)):
        total+=1
        p=np.array(p); p=p/p[0]
        if len(p)<3 or min(p)<=0:continue
        roots=np.roots(p[::-1])
        if max(abs(roots.imag))>1.e-6*max(1.,max(abs(roots))):
            print("CANDIDATE",r,supports,ns_i,p,roots,flush=True)
            raise SystemExit
        z=np.sort(-roots.real)
        if min(z)<=0:continue
        mesh=min(z[1:]/z[:-1])
        if mesh<best[0]:best=(mesh,(r,supports,ns_i,p,z))
total=0;best=(1.e9,None)
for it in range(1200):
    r=rng.choice([5,6,7,8,9,10])
    k=rng.choice([3,4,5,6])
    dim=rng.choice([r,r,r+2])
    supports=[sum(1<<j for j in rng.sample(range(dim),rng.randint(1,min(dim,6)))) for _ in range(k)]
    ns=[tuple(rng.choice([s.bit_count(),s.bit_count()+1,9,24,80,300,1500]) for s in supports) for _ in range(36)]
    search(supports,r,ns)
    if it%100==99:print(it+1,total,"best mesh",best,round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>175:break
print("total",total,"closest",best)
```
