```python
import numpy as np
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from scipy.integrate import quad
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In the cell-centred barycentric grid, lambda_i=(i+1/2)/(n+2).
# Marginal scale: each ordered small-pair cell has mass 1.
def experiment(n):
    N=n+2
    orb=[v for v in combinations_with_replacement(range(n+1),4) if sum(v)==n]
    cells=defaultdict(dict)
    for o,v in enumerate(orb):
        for (i,j,k,l),cnt in Counter((v[a],v[b],v[c],v[d]) for a in range(4)
                for b in range(4) if b!=a for c in range(4) if c not in (a,b)
                for d in range(4) if d not in (a,b,c)).items():
            if i<=j and i+j<=n//2:
                p=i,j
                w,F=cells[p].get(o,(0.,0.))
                cells[p][o]=(w+cnt/24,F+cnt/24*((k-l)/N)**2)
    eq=[]; be=[]; ub=[]; bu=[]
    for p,row in cells.items():
        eq.append({o:w for o,(w,F) in row.items()}); be.append(1.)
    # Bin the actual middle disk in both short coordinates. Each row has sum 1.
    m=n//2+1
    def middle(i,k):
        lo,hi=-1+2*i/m,-1+2*(i+1)/m
        yl,yh=-1+2*k/m,-1+2*(k+1)/m
        def integr(x):
            r=np.sqrt(max(1.e-30,1-x*x))
            return (np.arcsin(np.clip(yh/r,-1,1))-np.arcsin(np.clip(yl/r,-1,1)))/np.pi
        pts=[s*np.sqrt(max(0.,1-y*y)) for y in [yl,yh] for s in [-1,1]]
        return m/2*quad(integr,lo,hi,points=[x for x in pts if lo<x<hi],epsabs=1.e-10)[0]
    for o,v in enumerate(orb):
        ties=[(a,b) for a in range(4) for b in range(4) if a!=b and v[a]+v[b]==n//2]
        if ties:
            a,b=ties[0]; c,d=[z for z in range(4) if z not in (a,b)]
            perms=24
            from math import factorial
            for z in Counter(v).values(): perms//=factorial(z)
            eq.append({o:1.});be.append(perms*middle(v[a],v[c]))
    # Hessian(F+((1-2(a+b))^2+2(a-b)^2)/4) <= 0.
    # A variable slack gamma replaces the required curvature 1.
    h=len(orb)
    for i,j in cells:
        for di,dj in [(1,0),(0,1),(1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)]:
            p=tuple(sorted([i+di,j+dj])); q=tuple(sorted([i-di,j-dj]))
            if p not in cells or q not in cells: continue
            row=defaultdict(float)
            for ij,f in [(p,1),(q,1),((i,j),-2)]:
                for o,(w,F) in cells[ij].items(): row[o]+=f*F
            row[h]=(2*(di+dj)**2+(di-dj)**2)/N**2
            ub.append(row);bu.append(0.)
    def mat(rows):
        r=[];c=[];v=[]
        for i,row in enumerate(rows):
            for j,x in row.items():r.append(i);c.append(j);v.append(x)
        return coo_matrix((v,(r,c)),shape=(len(rows),h+1)).tocsr()
    res=linprog([0]*h+[-1],A_eq=mat(eq),b_eq=be,A_ub=mat(ub),b_ub=bu,
                bounds=[(0,None)]*h+[(None,None)],method='highs')
    print(n,len(orb),res.message, None if not res.success else res.x[-1],flush=True)

for n in [12,16,20,24,32,40]:
    experiment(n)
```
