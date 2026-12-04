```python
from itertools import combinations, permutations, product
from fractions import Fraction
from math import lcm
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog

E = list(combinations(range(6), 2))
I = np.array([[int(v in e) for e in E] for v in range(6)])
cuts = np.array(list(product(range(3), repeat=6)))
A,B,R = (cuts==1), (cuts==2), (cuts==0)
sgn = B.astype(int)-A
cost = np.stack([B[:,i].astype(int)*(~A[:,j]) + B[:,j].astype(int)*(~A[:,i])
                 for i,j in E], axis=1)
C = list(map(tuple,cost.tolist()))
CS = np.sort(cost,axis=1)
rr = R.sum(axis=1)

def run(k, wmin, shapes, budget):
    start = monotonic()
    ticks, levels = Counter(), Counter()
    base = [tuple(int(h==j) for h in range(15))+(-1,0) for j in range(15)]
    base += [(-1,)*15+(k+5,-k), (0,)*15+(-1,-wmin)]
    base += [tuple(map(int,I[i]-I[i+1]))+(0,0) for i in range(5)]
    def lp(path):
        if monotonic()-start > budget:
            raise TimeoutError
        ticks["LP"]+=1
        H=np.array(base+list(path),dtype=np.int64)
        M=np.column_stack((H[:,:-1],-np.ones(len(H))))
        sol=linprog([0]*16+[1],A_ub=M,b_ub=H[:,-1],bounds=(0,None),method="highs")
        assert sol.success,sol.message
        if sol.fun<1e-8:
            return sol.x[:16]
        nz=np.flatnonzero(-sol.ineqlin.marginals>1e-10)
        lam=[Fraction(float(-sol.ineqlin.marginals[i])).limit_denominator(10**7) for i in nz]
        scale=lcm(*(t.denominator for t in lam))
        nums=[int(t*scale) for t in lam]
        total=[sum(t*int(H[i,j]) for i,t in zip(nz,nums)) for j in range(17)]
        assert min(nums)>=0 and min(total[:-1])>=0 and total[-1]<0
        ticks["exact Farkas"]+=1
        return None

    maxc=[0]+[max(c for c in range(1,r+1)
              if (c-1)*(r-c+1)+(c-1)*(c-2)//2<=9-k) for r in range(1,7)]
    hbound=np.array(maxc)[rr]
    # When B is empty h counts components with odd sum of target degrees,
    # hence cannot exceed the number of odd target entries in R.
    ds=list(dict.fromkeys(d for s in shapes for d in sorted(set(permutations(s)))))
    root_ok={}
    options={}
    origin={}
    for d in ds:
        ss=sgn@d
        hb=np.where(B.any(axis=1),hbound,np.minimum(hbound,R@(np.array(d)%2)))
        rhs=ss+hb-2
        slope=CS[:,:k+5].sum(axis=1)-ss
        possible=np.flatnonzero((slope<0)|(slope*wmin+k*CS[:,k+5]<=rhs))
        rows=set()
        for u in possible:
            row=C[u]+(-int(ss[u]),int(rhs[u]))
            if row not in root_ok:
                root_ok[row]=lp([row]) is not None
            if root_ok[row]:
                rows.add(row)
                origin[d,row]=u
        options[d]=tuple(sorted(rows))
    ds.sort(key=lambda d:len(options[d]))
    ars={d:np.array(options[d],dtype=float).reshape(-1,17) for d in ds}
    print("root",k,"profiles",len(ds),"first options",[(d,len(options[d])) for d in ds[:6]],
          "LPs",ticks["LP"],flush=True)
    for d in ds[:2]:
        if len(options[d])<=8:
            print("cuts",k,d,[(tuple(cuts[origin[d,r]]),r[-2:]) for r in options[d]],flush=True)
    dead=set()
    found=None
    def search(path, used):
        nonlocal found
        levels[len(path)]+=1
        key=frozenset(path)
        if key in dead:
            return True
        x=lp(path)
        if x is None:
            dead.add(key)
            return True
        xx=np.append(x,-1)
        for d in ds:
            if d in used:
                continue
            if len(options[d])==0 or (ars[d]@xx).min()>1e-7:
                result=all(search(path+(r,),used|{d}) for r in options[d])
                if result: dead.add(key)
                return result
        print("survivor",k,"w",x[-1],"m",np.round(x[:-1],5),"depth",len(path),flush=True)
        found=x
        return False
    try:
        result=search((),set())
        print("finished",k,"excluded all" if result else "not excluded",
              "levels",sorted(levels.items()),dict(ticks),"sec",round(monotonic()-start,2),flush=True)
    except TimeoutError:
        print("time limit",k,"levels",sorted(levels.items()),dict(ticks),flush=True)
run(6,4,[(1,2,2,2,2,3),(2,2,2,2,2,2)],40)
run(5,8,[(1,1,2,2,2,2),(0,2,2,2,2,2),(1,1,1,2,2,3)],220)
```
