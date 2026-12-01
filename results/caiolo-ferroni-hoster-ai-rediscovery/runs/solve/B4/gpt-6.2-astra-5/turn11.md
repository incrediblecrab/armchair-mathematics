```python
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
import numpy as np, sympy as sp, random, time
from functools import lru_cache as C

@C(None)
def terms(r,k,ts,lines):
    cnt=Counter()
    for w in permutations(range(r)):
        S=[j for j in range(r-1) if w[j]<w[j+1]]
        if r-2 in S or any(b==a+1 for a,b in zip(S,S[1:])):continue
        pos=w.index
        inv=sum(pos(i)<pos(j) for i in range(k) for j in range(i))
        inv+=sum(pos(k+i)<pos(j) for i,t in enumerate(ts) for j in range(t))
        lmask=sum(1<<i for i in range(lines) if pos(k+len(ts)+i)<pos(0))
        cnt[len(S),inv,lmask]+=1
    return tuple((d,i,m,v) for (d,i,m),v in cnt.items())
start=time.time();best=(1000,None);random.seed(192)
for r in range(5,9):
    for k in range(1,r+1):
        for l in range(r-k+1):
            for ts in combinations_with_replacement(range(0,k+1),r-k-l):
                T=terms(r,k,ts,l)
                for q in (2,7,128,65536):
                    for z in range(3 if l else 1):
                        qs=[random.choice((1,2,10,128,65536,4294967296)) for _ in range(l)]
                        b=[1]*(1<<l)
                        for j in range(1,len(b)):b[j]=b[j&(j-1)]*qs[(j&-j).bit_length()-1]
                        qp=[q**j for j in range(r*r)]
                        g=[0]*((r-1)//2+1)
                        for d,i,m,v in T:g[d]+=v*qp[i]*b[m]
                        a=(g[0]/g[-1])**(1/(len(g)-1))
                        roots=np.sort(np.roots([w/g[0]*a**i for i,w in enumerate(g)][::-1]))
                        if max(abs(roots.imag))>0.000001:
                            print('bad',r,k,ts,l,qs,q,g,flush=True);raise SystemExit
                        sep=min(np.diff(roots)/abs(roots[1:]))
                        if sep<best[0]:best=(sep,(r,k,ts,qs,q,g))
                if time.time()-start>210:print('best',best);raise SystemExit
    print(r,best,flush=True)
```
