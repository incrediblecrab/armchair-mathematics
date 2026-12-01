```python
from cfh_probe import *
from itertools import combinations_with_replacement
import math, numpy as np, time
start=time.time()
best=[]; tested=0
def check(T):
    global tested
    a=h(T); deg=len(a)-1
    if deg<2: return
    s=(a[0]/a[-1])**(1/deg)
    roots=np.roots([b/a[0]*s**i for i,b in enumerate(a)][::-1])
    tested+=1
    if max(abs(x.imag) for x in roots)>1e-5 and not exact(a): print('FOUND',T,a,flush=True); raise SystemExit
    roots=sorted(abs(x) for x in roots)
    sep=min(math.log(v/u) for u,v in zip(roots,roots[1:]))
    if len(best)<8 or sep<best[-1][0]:
        best.append((sep,T));best.sort();del best[8:]
for q in (2,3,7,31):
    for c in (0,1,2,4):
        for k in (2,3,4):
            for p in combinations_with_replacement(range(1,6 if k==2 else 4),k):
                T=bouquet(q,c,p)
                for r in range(5,rk(T)+1): check(trunc(r,T))
print('bouquets',tested, best[:3], time.time()-start,flush=True)
rng=np.random.default_rng(16)
for j in range(1000):
    Ts=[]
    for i in range(int(rng.integers(2,5))):
        d=int(rng.integers(1,6));q=int(rng.choice([1,2,3,7,101]))
        U=unif(d,d+int(rng.choice([1,3,9,99,99999]))) if rng.random()<.5 else ('pg',q,d)
        if Ts and rng.random()<.4:
            U=ds(Ts.pop(),U); U=trunc(int(rng.integers(2,rk(U)+1)),U)
        Ts.append(U)
    T=ds(*Ts)
    for r in range(5,rk(T)+1):check(trunc(r,T))
    if j%40==0:
        quot.cache_clear();h.cache_clear()
print('all',tested, best,time.time()-start)
```
