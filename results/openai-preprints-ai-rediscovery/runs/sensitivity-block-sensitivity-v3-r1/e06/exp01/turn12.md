```python
from itertools import product, combinations
from math import lcm, gcd
from fractions import Fraction
from functools import reduce
from scipy.optimize import linprog
import numpy as np

# Universal dual prices, valid with absent block sizes as well. A price
# vector proves one inequality for every profile with the specified guard.
def price_system(guard):
    keys=['S2','S3','S4','S5','T2','T3','T4','T5','G',
          'A1','B1','A2','B2','C3','C4','C5',
          'F0','F1','F2','F3','R0','R1','R2','R3','P1','P2']
    mat=[]
    def row(terms):
        r=np.zeros(len(keys),dtype=int)
        for k,n in terms: r[keys.index(k)]+=n
        mat.append(r)
    def cap(k,j):
        return ('A' if k==2 else 'B')+str(j) if j<=2 else 'C'+str(j)
    for k in range(2,6):
        row([('S'+str(k),-1),('T'+str(k),2)]+([('G',1)] if k==2 and guard else []))
        for j in range(1,6):
            row([(cap(k,j),1),('T'+str(k),-1)]+
                ([('G',-1)] if k==2 and j==1 and guard else []))
            if k>2 and j<k: row([(cap(k,j),1),('S'+str(k),-1)])
    for h in range(4):
        row([('S2',-1),('A1',1),('F'+str(h),1),('R'+str(h),1)])
    for j in (1,2):
        for h in range(6-j):
            row([('P'+str(j),1),('A'+str(j),-(5-j-h)),('B'+str(j),-h)]
                +([('R'+str(h),-(4-h))] if j==1 and h<4 else [])
                +([('F'+str(h),-2)] if j==2 else []))
    return keys,np.array(mat)
def boundrow(p,keys):
    b={k:0 for k in keys}
    b['P1'],b['P2']=p[:2]
    for k in range(2,6): b['S'+str(k)]=-k*p[k-1]
    for k in range(3,6): b['C'+str(k)]=(5-k)*p[k-1]
    return np.array([b[k] for k in keys])
def candidates(N):
    return [(a,d,e,h,26-a-d-e-h) for a in range(6) for d in range(27-a)
            for e in range(27-a-d) for h in range(27-a-d-e)
            if a+2*d+3*e+4*h+5*(26-a-d-e-h)==N]
for guard in (False,True):
    keys,M=price_system(guard)
    ps=[p for p in candidates(60) if (p[0]==5)==guard]
    B=np.array([boundrow(p,keys) for p in ps])
    found=set()
    for b in B:
        res=linprog(np.ones(len(keys)),A_ub=np.vstack([-M,b]),b_ub=[0]*len(M)+[-1],method='highs')
        if not res.success: continue
        f=[Fraction(x).limit_denominator(10000) for x in res.x]
        D=lcm(*(x.denominator for x in f))
        u=np.array([int(x*D) for x in f])
        u//=reduce(gcd,u,0)
        assert np.all(u>=0) and np.all(M@u>=0) and b@u<0
        found.add(tuple(u))
    remaining=set(range(len(ps))); certs=[]
    while found:
        u=max(found,key=lambda u:(sum(B[i]@u<0 for i in remaining),-sum(u)))
        excl={i for i in remaining if B[i]@u<0}
        if not excl: break
        remaining-=excl; found.remove(u); certs.append(u)
        print('guard',guard,'new',len(excl),'price',list(map(int,u)))
    print('survivors',len(remaining),[ps[i] for i in sorted(remaining)])
    # These exact duals can be tested at other support sizes without LP.
    for N in range(56,68):
        surv=[p for p in candidates(N) if (p[0]==5)==guard and
              all(boundrow(p,keys)@u>=0 for u in certs)]
        print('N',N,'surviving',len(surv),'prior pair cap',
              sum(p[1]<=[22,20,18,16,13,10][p[0]] for p in surv))
```

