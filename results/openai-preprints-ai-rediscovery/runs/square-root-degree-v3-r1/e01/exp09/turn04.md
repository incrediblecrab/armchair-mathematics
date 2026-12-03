```python
from itertools import combinations
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def centered(a,j,u,p):
    return sum(comb(j,i)*comb(a-j,u-i)*p**i*(-1)**(u-i)
               for i in range(max(0,u-a+j),min(j,u)+1))

def compact(b,d):
    odd = b==5
    sizes = [1,3] if odd else [1]
    q = 4 if odd else 1
    D = 1<<b
    nums = np.arange(D)
    pop = np.array([i.bit_count() for i in range(D)])
    if odd:
        H = 1-2*(pop[nums[:,None]&nums[None,:]]%2)
        W = []
        for lo in range(0,65536,1024):
            v = 1-2*((np.arange(lo,lo+1024)[:,None]>>np.arange(16))&1)
            w = np.column_stack((v,-v[:,::-1])) @ H
            w = w[w[:,31]==0]
            assert np.all(w%8==0)
            W.append(w//8)
        W = np.vstack(W)
    terms = [(s,u,v) for s in sizes for u in range(s+1) for v in range(b-s+1)
             if u+v>(d-s)//2]
    base,dirs,weights = [],[],[]
    for t in range(b+1):
        m = pop[nums&((1<<t)-1)]
        keys = [(s,j) for s in sizes for j in range(max(0,t-b+s),min(t,s)+1)]
        if odd:
            div = np.array([3**max(0,int(j)-(d-int(s))//2) if s in sizes else 1
                            for s,j in zip(pop,m)])
            A = W[np.all(W%div==0,axis=1)]
            Z = np.unique(np.column_stack([A[:,(pop==s)&(m==j)].sum(axis=1)
                                           for s,j in keys]),axis=0)
        else:
            I = np.eye(len(keys),dtype=int)
            Z = np.vstack((I,-I))
        base.append(Z@np.array([3**j if s==1 else 0 for s,j in keys]))
        dirs.append(Z@np.array([[centered(s,j,u,1)*centered(b-s,t-j,v,3) if ss==s else 0
                                 for ss,u,v in terms] for s,j in keys]))
        weights.append(comb(b,t)*3**(b-t))
    ac = np.vstack(dirs)
    ab = np.concatenate(base)
    am = np.repeat(-np.eye(b+1),[len(v) for v in base],axis=0)
    target_sq = F(7) if odd else F(81,16)
    for count in range(len(terms)+1):
        best = None
        for support in combinations(range(len(terms)),count):
            G = np.column_stack((am,ac[:,support]))
            res = linprog(weights+[0]*count,A_ub=G,b_ub=-ab,
                          bounds=(None,None),method='highs')
            if not res.success or res.fun/(q*4**b)>=float(target_sq)**0.5-1e-10:
                continue
            for scale in range(1,1025):
                coeff = np.rint(res.x[b+1:]*scale).astype(int)
                maxima = [int(np.max(scale*v+g[:,support]@coeff)) for v,g in zip(base,dirs)]
                U = F(sum(w*h for w,h in zip(weights,maxima)),scale*q*4**b)
                if U**2<target_sq:
                    key = (scale,max((abs(int(i)) for i in coeff),default=0),U)
                    if best is None or key<best[0]:
                        best = key,[(terms[i],int(a)) for i,a in zip(support,coeff)],maxima
                    break
        if best is not None:
            print("b =",b,"scale, largest numerator, exact upper =",best[0],
                  "terms and numerators =",best[1],"local maxima numerators =",best[2],flush=True)
            return
    raise AssertionError("no certificate")

compact(5,7)
compact(6,4)
```
