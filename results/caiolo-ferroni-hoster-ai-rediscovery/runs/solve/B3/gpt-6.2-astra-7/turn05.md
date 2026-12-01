```python
from itertools import permutations
from math import comb
import numpy as np
rng=np.random.default_rng(413)
for n in range(5,10):
    rows=[[] for i in range((n-1)//2+1)]
    for p in permutations(range(n)):
        if p[-2]<p[-1]:continue
        asc=[j for j in range(n-1) if p[j]<p[j+1]]
        if any(b-a==1 for a,b in zip(asc,asc[1:])):continue
        c=[0]*(n-1)
        for j,x in enumerate(p):
            if x<n-1:c[x]=sum(y>x for y in p[j+1:])
        rows[len(asc)].append(c)
    rows=[np.array(a,dtype='d') for a in rows]
    print('rank',n,[len(a) for a in rows],flush=True)
    best=(1,None)
    for it in range(8):
        lq=rng.choice([0,0,0,.693,1.099,2.079,4.615,9,15,25],(n-1,128))
        gs=np.array([np.exp(-a@lq).sum(axis=0) for a in rows])
        for j,g in enumerate(gs.T):
            scale=np.exp((np.log(g[0])-np.log(g[-1]))/(len(g)-1))
            z=np.roots((g*scale**np.arange(len(g)))[::-1])
            if max(abs(z.imag)/abs(z))>1.e-6:
                print('candidate',n,lq[:,j],g,z,flush=True);raise SystemExit
            a=sorted(-z.real);s=min((v-u)/(v+u) for u,v in zip(a,a[1:]))
            if s<best[0]:best=s,list(lq[:,j])
    print('closest',best,flush=True)
```

