```python
import math,itertools,random,time
from functools import lru_cache
import numpy as np
start=time.monotonic(); random.seed(91122)
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def gamma(R,C):
    hs=[]
    for i,(r,c) in enumerate(zip(R,C)):
        m={i:1}
        for j in sorted(c,reverse=True):
            z=m.get(j,0)
            if z:
                for k,v in C[j].items():
                    if k!=j:m[k]=m.get(k,0)-z*v
        h=[(-1)**r*m.get(0,0)]+[0]*max(0,r-1)
        for j,t in m.items():
            d=r-R[j]
            if d>=2:
                for a,v in enumerate(hs[j]):
                    z=t*(-1)**d*v
                    for b in range(1,d): h[a+b]+=z
        hs.append(h)
    p=hs[-1][:];d=len(p)-1;g=[]
    for k in range(d//2+1):
        a=p[k];g.append(a)
        for i in range(d-2*k+1):p[k+i]-=a*math.comb(d-2*k,i)
    assert not any(p)
    return g
def stat(g):
    if len(g)<3 or not g[-1]:return float('inf')
    u=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    z=np.roots([math.exp(math.log(v)+i*u-math.log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(z.imag))>1.e-6:return -float(max(abs(z.imag)))
    z=sorted(abs(z.real));return min(b/a for a,b in zip(z,z[1:]))
def schubert(n,c,mask,q):
    k=len(n)
    def rk(t):
        return sum(t)-max(itertools.accumulate((a+b-d for a,b,d in zip(t,c,n)),initial=0))
    def admiss(t):
        return any(t) and mask[max(i for i in range(k) if t[i])] or not any(t)
    rr={t:rk(t) for t in itertools.product(*(range(v+1) for v in n)) if admiss(t)}
    pairs=sorted((r,t) for t,r in rr.items() if not any(rr.get(t[:i]+(t[i]+1,)+t[i+1:])==r for i in range(k)))
    C=[];R=[]
    if pairs[0][0]!=0 or sum(r==0 for r,t in pairs)!=1:raise ValueError(pairs)
    for i,(r,t) in enumerate(pairs):
        row={}
        for j,(_,v) in enumerate(pairs[:i+1]):
            if all(a<=b for a,b in zip(v,t)):
                h=1;delta=0
                for a,b in zip(v,t):
                    h*=Q(b,a,q)*q**(a*delta);delta+=b-a
                row[j]=h
        C.append(row);R.append(r)
    return gamma(R,C)
count=0;best=(float('inf'),)
while time.monotonic()-start<210:
    k=random.choices([2,3,4,5],[.32,.42,.2,.06])[0]
    n=tuple(random.randint(1,8) for i in range(k))
    if math.prod(t+1 for t in n)>650:continue
    c=[];room=0
    for v in n:
        room+=v; a=random.choice([0,0,random.randint(0,room)])
        room-=a;c.append(a)
    if not 5<=room<=18:continue
    mask=[random.randrange(2) for i in range(k-1)]+[1];q=random.choice([2,3,5,11,37,251,4099])
    g=schubert(n,c,mask,q);st=stat(g);count+=1
    if st<best[0]:best=st,(n,c,mask,q),g
    if st<0:break
print("Schubert projections with layer deletions:",count,best)
```
