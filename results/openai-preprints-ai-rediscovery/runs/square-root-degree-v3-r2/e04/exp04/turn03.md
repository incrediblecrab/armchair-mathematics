```python
from itertools import product
from math import comb, prod, isqrt
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

def K(n,k,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,k-i)
               for i in range(max(0,k+h-n), min(k,h)+1))
def compress(N):
    W=(1,2,3)
    cells=list(product(*(range(n+1) for n in N)))
    mass=[prod(comb(n,t) for n,t in zip(N,h)) for h in cells]
    cost=lambda s:sum(k*w*w for k,w in zip(s,W))
    odd=[s for s in cells if sum(s)%2]
    allcost=sorted(set(map(cost,odd)))
    phi={s:[prod(K(n,k,t) for n,k,t in zip(N,s,h)) for h in cells] for s in odd}
    L=[sum(w*(n-2*t) for n,t,w in zip(N,h,W)) for h in cells]
    def get(B,d):
        def ok(C):
            den=next(iter(C.values())).denominator if len(C)==1 else 1
            g=sum(m*abs(x-sum(c*phi[s][i] for s,c in C.items()))
                  for i,(x,m) in enumerate(zip(L,mass)))
            return g*g<=65536*d
        if not B: return {} if ok({}) else None
        A=np.array([phi[s] for s in B],dtype=float).T
        I=-np.eye(len(cells))
        r=linprog([0]*len(B)+mass,A_ub=np.block([[A,I],[-A,I]]),
                  b_ub=np.r_[L,-np.array(L)],bounds=(None,None),method='highs')
        assert r.success
        if r.fun**2>65536*d+1e-4: return None
        for den in [1,2,3,4,6,8,12,16,24,32,48,64,96,120,240,480,None]:
            C={s:(Q(round(x*den),den) if den else Q(float(x)).limit_denominator(10**6))
               for s,x in zip(B,r.x)}
            C={s:c for s,c in C.items() if c}
            if ok(C): return C
        raise ValueError((N,d,r.fun))
    rows=[]
    while allcost:
        d=allcost[0]
        lo=0; hi=len(allcost)
        while lo+1<hi:
            j=(lo+hi)//2
            if get([s for s in odd if cost(s)>allcost[j]],d) is None: hi=j
            else: lo=j
        B=[s for s in odd if cost(s)>allcost[lo]]
        C=get(B,d)
        assert C is not None
        # Prefer sparse ambient certificates, even if not norm-optimal.
        B=list(C)
        for s in sorted(B,key=lambda s: abs(C[s])):
            if s not in B: continue
            R=get([t for t in B if t!=s],d)
            if R is not None: B=list(R)
        C=get(B,d)
        end=allcost[hi]-1 if hi<len(allcost) else sum(n*w*w for n,w in zip(N,W))
        g=sum(m*abs(x-sum(c*phi[s][i] for s,c in C.items()))
              for i,(x,m) in enumerate(zip(L,mass)))
        assert all(cost(s)>end for s in C) and g*g<=65536*d
        rows.append((d,end,C,g/256))
        allcost=allcost[hi:]
    return rows

sizes=[]
for N in [(3,3,2)]+[(a,b,8-a-b) for a in range(1,7) for b in range(1,8-a)
                      if (a,b,8-a-b)!=(3,3,2)]:
    rows=compress(N)
    sizes.append((len(rows),sum(len(C) for _,_,C,_ in rows)))
    if N==(3,3,2):
        for d,e,C,g in rows:
            print(d,e,"upper",g,"shifts",[(s,str(c)) for s,c in C.items()],flush=True)
    else: print(N,sizes[-1],flush=True)
print("totals",*map(sum,zip(*sizes)))
```
