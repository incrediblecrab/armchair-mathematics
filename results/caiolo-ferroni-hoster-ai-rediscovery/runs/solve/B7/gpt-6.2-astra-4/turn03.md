```python
from pathlib import Path
w=Path('/tmp/cfh-search-xcsd3w9g')
import sys; sys.path.insert(0,str(w))
from mat import *
import random, time, numpy as np
rng=random.Random(301)
def close(g):
    g=np.array([v/g[0] for v in g])
    if len(g)<3:return 1.
    roots=sorted(np.abs(np.roots(g[::-1])))
    return min((v-u)/(u+v) for u,v in zip(roots,roots[1:]))
best=(1,None); start=time.time()
for i in range(12000):
    d=rng.randrange(5,11)
    def randbase(r):
        q=rng.choice([2,3,7,31,1024,65537])
        return rng.choice([P(r,q),A(r,q),U(r,r+rng.choice([2,10,100,10**5])),B(r)])
    z=randbase(rng.randint(2,d))
    while z[1]<d or (rng.random()<.25 and z[1]<13):
        j=rng.randrange(1,1+min(6,d+2-z[1])) if z[1]<=d+1 else 1
        z=prod(z,randbase(j))
        if z[1]>2 and rng.random()<.45:z=trunc(z,rng.randrange(max(2,z[1]-3),z[1]+1))
    z=trunc(z,d)
    g=gamma(H(z))
    v=close(g)
    if v<best[0]:best=v,(z,g)
    if not cert(g):print("FOUND",z,H(z),g);break
    if i%100==99:
        for f in [cuts,H,mob]:f.cache_clear()
    if time.time()-start>160:break
print("checked",i+1,"closest",best)
```
