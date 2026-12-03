```python
# Screen all refinements at once by looking for a volume dual. The density is
# constant on cells floor(N*lambda_i)=k_i and invariant under vertex permutations.
from collections import Counter
from itertools import combinations_with_replacement
from fractions import Fraction as F
from math import factorial, prod, gcd, sqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def make_model(N):
    keys = [k for k in combinations_with_replacement(range(N),4)
            if 1 <= N-sum(k) <= 3]
    idx = {k:i for i,k in enumerate(keys)}
    # Volumes in d(lambda_1)d(lambda_2)d(lambda_3), multiplied by 6*N^3.
    V = [24//prod(factorial(n) for n in Counter(k).values())
         * (1,4,1)[N-sum(k)-1] for k in keys]
    assert sum(V)==N**3
    rows = {'E':set(),'M':set(),'A':set()}
    def save(kind,D,ct):
        if not ct: return
        g = gcd(D,*ct.values())
        rows[kind].add((D//g,tuple(sorted((j,h//g) for j,h in ct.items()))))

    # Edge shadow coordinates p,q = two stationary N*lambda_i. Inside each
    # floor square the marginal is affine on both sides of p+q=integer.
    for i in range(N):
        for j in range(i,N-i):
            for p in (i,i+1):
                for q in (j,j+1):
                    ct = Counter(idx[tuple(sorted((i,j,h,N-p-q-1-h)))]
                                 for h in range(N-p-q))
                    save('E',N,ct)

    def chord(kind,U,b,a,lo,hi):
        # t is in ticks of 1/U in the N-scaled simplex; all break times integral.
        if hi<=lo: return
        times = {lo,hi}
        for v,s in zip(b,a):
            left,right = sorted((v+s*lo,v+s*hi))
            for k in range(left//U+1,(right-1)//U+1):
                assert (k*U-v)%s==0
                times.add((k*U-v)//s)
        times = sorted(times)
        ct = Counter()
        for h,l in zip(times,times[1:]):
            k = tuple(sorted((2*v+s*(l+h))//(2*U) for v,s in zip(b,a)))
            ct[idx[k]] += l-h
        save(kind,N*U,ct)

    # Midpoint shadow p,q = two sums N*(lambda_0+lambda_i).
    # All break-order changes are on p,q,p+q,p-q integral, so vertices
    # are half-integral. Signed Cartesian permutations reduce to this wedge.
    for q in range(N+1):
        for p in range(q+1):
            chord('M',2,(0,p,q,2*N-p-q),(1,-1,-1,1),0,p)

    # Altitude shadow p,q = consecutive differences of the other three
    # sorted barycentrics, scaled by N. Break-order lines have normals
    # (1,0),(0,1),(1,1),(2,1),(1,2),(1,-1), with determinants <=3.
    for d in (1,2,3):
        U = 3*d
        for q in range(N*d//2+1):
            for p in range(N*d-2*q+1):
                if gcd(d,gcd(q,p))!=1: continue
                b = (U*N-3*p+3*q,3*p,0,-3*q)
                chord('A',U,b,(-3,1,1,1),3*q,b[0]//3)
    return keys,V,rows

def screen(N,mode,model,deadline):
    keys,V,rows = model
    n = len(keys)
    # Allowed projection densities for mass 1 (physical area/sqrt(2)).
    # Use rational lower approximations for the two irrational capacities.
    cap = {'E':F(4),'M':F(181,64),'A':F(209,128)}
    assert cap['M']**2<8 and cap['A']**2<F(8,3)
    ii,jj,vv,rhs = [],[],[],[]
    for k in mode:
        for D,row in sorted(rows[k]):
            r = len(rhs)
            for j,h in row:
                ii.append(r); jj.append(j); vv.append(h/D)
            if k!='E':
                ii.append(r); jj.append(n); vv.append(-float(cap[k]))
            rhs.append(4 if k=='E' else 0)
    B = coo_matrix((vv,(ii,jj)),shape=(len(rhs),n+1)).tocsr()
    # Fix full target mass; minimize the common utilization of M/A capacity.
    s = linprog(np.r_[np.zeros(n),1.],A_ub=B,b_ub=rhs,
                A_eq=[np.r_[np.array(V)/(6*N**3),0.]],b_eq=[1.],
                bounds=(0,None),method='highs-ds',
                options={'time_limit':max(1,min(35,deadline-monotonic())),
                         'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    if not s.success:
        print(N,mode,s.message,flush=True)
        return False
    print(N,mode,'density orbits',n,'fiber inequalities',len(rhs),
          'mixed utilization',s.fun,flush=True)
    if s.fun>1+1e-9: return False
    for lim in (256,4096,65536,1000000):
        x = [F(float(z)).limit_denominator(lim) for z in s.x[:-1]]
        if min(x)<0 or sum(a*b for a,b in zip(V,x))!=6*N**3: continue
        if any(sum(h*x[j] for j,h in row)>cap[k]*D for k in mode for D,row in rows[k]):
            continue
        print('EXACT all-tile volume certificate',N,mode,'nonzero coefficients:',
              [(k,str(y)) for k,y in zip(keys,x) if y],flush=True)
        return True
    print('feasible numerically, not rationally reconstructed',flush=True)
    return False

deadline = monotonic()+265
done = set()
for N in (2,4,6,8,12,16,20,24,32):
    if monotonic()>deadline: break
    model = make_model(N)
    for mode in ('EMA','EM','EA'):
        if mode in done or monotonic()>deadline: continue
        if screen(N,mode,model,deadline): done.add(mode)
        if 'EMA' in done: break
    if 'EMA' in done: break
```
