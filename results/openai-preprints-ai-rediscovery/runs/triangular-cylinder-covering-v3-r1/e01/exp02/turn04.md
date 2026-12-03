```python
from collections import Counter
from itertools import combinations_with_replacement
from fractions import Fraction as F
from math import gcd, factorial, prod, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In N-scaled barycentric coordinates, cut at integer lambda_i AND integer
# lambda_i+lambda_j. Each floor-cell octahedron splits into eight equal
# tetrahedra, coned from its center to y_i=0 or y_i=1 (y_i=fractional part).
def model(N):
    keys,V = [],[]
    for k in combinations_with_replacement(range(N),4):
        s = N-sum(k)
        if s not in (1,2,3): continue
        mult = Counter(k)
        orb = 24//prod(factorial(n) for n in mult.values())
        if s!=2:
            keys.append((k,0,-1))
            V.append(2*orb)
        else:
            for a,m in sorted(mult.items()):
                for sign in (-1,1):
                    keys.append((k,sign,a))
                    V.append(orb*m)
    assert sum(V)==2*N**3
    idx = {k:i for i,k in enumerate(keys)}
    rows = {c:set() for c in 'EMA'}
    z = (0,0,0,0)
    def chord(kind,U,b,a,lo,hi,per):
        if hi<=lo: return
        times = {lo,hi}
        for v,s in list(zip(b,a))+[(b[0]+b[i],a[0]+a[i]) for i in (1,2,3)]:
            if not s: continue
            left,right = sorted((v+s*lo,v+s*hi))
            for k in range(left//U+1,(right-1)//U+1):
                assert (k*U-v)%s==0
                times.add((k*U-v)//s)
        times = sorted(times)
        L = 32*U
        mids = [([16*(2*v+s*(l+h)) for v,s in zip(b,a)],h-l)
                for l,h in zip(times,times[1:])]
        for shift in per:
            ct = Counter()
            for nums,length in mids:
                n = [v+t for v,t in zip(nums,shift)]
                kval = [v//L for v in n]
                k = tuple(sorted(kval))
                if N-sum(k)!=2:
                    label = (k,0,-1)
                else:
                    dev = [2*(v%L)-L for v in n]
                    i = max(range(4),key=lambda j:abs(dev[j]))
                    assert sum(abs(v)==abs(dev[i]) for v in dev)==1,(kind,b,shift,n,dev)
                    label = (k,1 if dev[i]>0 else -1,kval[i])
                ct[idx[label]] += length
            D = U*N
            g = gcd(D,*ct.values())
            rows[kind].add((D//g,tuple(sorted((j,h//g) for j,h in ct.items()))))

    # Break times for E have affine parts 0,p,q,p+q up to signs/translation;
    # those for M also have (p+q)/2. The break-order vertices are half-integral.
    # Take all side limits for parallel tile walls; at other walls the marginal
    # is continuous. Lengths are evaluated AT the vertex, shifts only label cells.
    dirs = [(s*x,s*y) for x,y in [(1,1),(2,-1),(1,-2)] for s in (-1,1)]
    for q in range(2*N+1):
        for p in range(min(q,2*N-q)+1):
            shifts = [(x,y,0,-x-y) for x,y in dirs if (p or x>0) and (q or y>0)]
            chord('E',2,(p,q,0,2*N-p-q),(0,0,1,-1),0,2*N-p-q,shifts)
    for q in range(N+1):
        for p in range(q+1):
            shifts = [(0,x,y,-x-y) for x in (-1,1) for y in (-1,1)]
            U = 4
            chord('M',U,(0,2*p,2*q,U*N-2*p-2*q),(1,-1,-1,1),0,2*p,shifts)
    # A has no parallel walls. Its break times, up to integer numerators,
    # have affine parts (-p+q)/3, -p, 0, q, -p/2, q/2, (-p+q)/2.
    # Every break-order line is an integer level of p,q,p+q,p-q,2p+q,p+2q.
    # Pair determinants have absolute value at most 3.
    for d in (1,2,3):
        U = 6*d
        for q in range(N*d//2+1):
            for p in range(N*d-2*q+1):
                if gcd(d,gcd(q,p))!=1: continue
                b = (U*N-6*p+6*q,6*p,0,-6*q)
                chord('A',U,b,(-3,1,1,1),6*q,b[0]//3,[z])
    return keys,V,rows

def screen(N,mode,data):
    keys,V,rows = data
    n = len(keys)
    cap = {'E':F(4),'M':F(181,64),'A':F(209,128)}
    ii,jj,vv,rhs = [],[],[],[]
    for kind in mode:
        for D,row in sorted(rows[kind]):
            i = len(rhs)
            for j,h in row:
                ii.append(i); jj.append(j); vv.append(h/D)
            if kind!='E':
                ii.append(i); jj.append(n); vv.append(-float(cap[kind]))
            rhs.append(4 if kind=='E' else 0)
    B = coo_matrix((vv,(ii,jj)),shape=(len(rhs),n+1)).tocsr()
    s = linprog(np.r_[np.zeros(n),1],A_ub=B,b_ub=rhs,
                A_eq=[np.r_[np.array(V)/(12*N**3),0]],b_eq=[1],
                bounds=(0,None),method='highs-ds',
                options={'time_limit':30,'primal_feasibility_tolerance':1e-9,
                         'dual_feasibility_tolerance':1e-9})
    if not s.success:
        print(N,mode,s.message,flush=True)
        return False
    print(N,mode,'density orbits',n,'fiber bounds',len(rhs),'utilization',s.fun,flush=True)
    if s.fun>1+1e-9: return False
    # Independently verify feasibility against integer chord lengths & volumes.
    for limit in (100,10000,10000000):
        x = [F(float(t)).limit_denominator(limit) for t in s.x[:-1]]
        if min(x)<0 or sum(a*b for a,b in zip(V,x))!=12*N**3: continue
        peak = {k:max(sum(h*x[j] for j,h in row)/D for D,row in rows[k]) for k in mode}
        if any(peak[k]>cap[k] for k in mode): continue
        den = lcm(*(v.denominator for v in x))
        print('EXACT',N,mode,'peak marginals',list(map(str,peak.values())),
              'denominator',den,'numerators in key order',[int(v*den) for v in x],flush=True)
        return True
    print('full mass numerically feasible; no exact reconstruction',flush=True)
    return False

end = monotonic()+265
done = set()
for N in (2,3,4,5,6,8,10,12,16,20,24):
    if monotonic()>end: break
    data = model(N)
    for mode in ('EMA','EM'):
        if mode not in done and monotonic()<end and screen(N,mode,data):
            done.add(mode)
        if 'EMA' in done: break
    if 'EMA' in done: break
```
