```python
from itertools import product
from math import comb, prod
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

def K(n,k,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,k-i)
               for i in range(max(0,k+h-n),min(k,h)+1))
W=(1,2,3)
def profiles():
    yield (3,3,2)
    for a in range(1,7):
        for b in range(1,8-a):
            if (a,b,8-a-b)!=(3,3,2): yield a,b,8-a-b

def sweep(N):
    cells=list(product(*(range(n+1) for n in N)))
    mass=[prod(comb(n,t) for n,t in zip(N,h)) for h in cells]
    odd=[s for s in cells if sum(s)%2]
    cost=lambda s:sum(k*w*w for k,w in zip(s,W))
    phi={s:[prod(K(n,k,t) for n,k,t in zip(N,s,h)) for h in cells] for s in odd}
    cnt={}; worst=Q(0); hard=[]; denom=1; largest=0
    for D in sorted(set(map(cost,odd))):
        # Remove missing singleton orbits from the objective for free.
        L=[sum(w*(n-2*t) for n,t,w in zip(N,h,W) if w*w<=D) for h in cells]
        bad=[s for s in odd if cost(s)>D]
        G=lambda r:sum(abs(x)*m for x,m in zip(r,mass))
        def good(g): return g*g<=256**2*D
        g=Q(G(L)); used='none'
        if not good(g):
            used='one'
            for s in bad:
                p=phi[s]
                weights=sorted((Q(x,y),abs(y)*m) for x,y,m in zip(L,p,mass) if y)
                tot=sum(z for _,z in weights); acc=0
                for c,z in weights:
                    acc+=z
                    if 2*acc>=tot: break
                gg=G([x-c*y for x,y in zip(L,p)])
                if gg<g: g=gg
                if good(g): break
        if not good(g):
            # Minimize the layer l1 distance to all forbidden odd orbits;
            # reconstruct shifts, then recheck the residual exactly.
            used='multi'
            A=np.array([phi[s] for s in bad],dtype=float).T
            I=-np.eye(len(cells))
            out=linprog([0]*len(bad)+mass,A_ub=np.block([[A,I],[-A,I]]),
                        b_ub=np.r_[L,-np.array(L)],bounds=(None,None),method='highs')
            assert out.success
            cs=[Q(float(x)).limit_denominator(10**6) for x in out.x[:len(bad)]]
            r=[x-sum(c*phi[s][i] for s,c in zip(bad,cs) if c) for i,x in enumerate(L)]
            g=G(r)
            largest=max(largest,sum(bool(c) for c in cs))
            denom=max(denom,max((c.denominator for c in cs),default=1))
            hard.append((D,sum(bool(c) for c in cs),str(g/256)))
            if not good(g): used='FAIL'
        worst=max(worst,Q(g*g,256**2*D))
        cnt[used]=cnt.get(used,0)+1
    print(N,cnt,'max ratio²',worst,'multi:',hard,'max denominator',denom,flush=True)
for N in profiles(): sweep(N)
```
