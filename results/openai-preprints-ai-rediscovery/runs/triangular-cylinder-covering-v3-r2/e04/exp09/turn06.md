```python
# Identify which midpoint offsets actually set the obstruction in the sharp-mass
# shared-cell dual. Also compare the cost of retaining only a central square
# or annulus of offset constraints.
from collections import Counter
from itertools import combinations_with_replacement
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

def investigate(n):
    keys=[a for a in combinations_with_replacement(range(n),4) if n-3<=sum(a)<n]
    ix={a:i for i,a in enumerate(keys)}
    def cell(*a): return ix[tuple(sorted(a))]
    def matrix(rows):
        I,J,V=[],[],[]
        for i,r in enumerate(rows):
            for j,v in r.items(): I.append(i); J.append(j); V.append(v)
        return coo_matrix((V,(I,J)),shape=(len(rows),len(keys)+1)).tocsr()
    E=[]; U=[]; M=[]; offsets=[]
    for a in range(n):
        for b in range(a,n-a):
            for j in range(3):
                L=n-a-b-j
                if L<=0: continue
                row=Counter(cell(i,L-1-i,a,b) for i in range(L))
                (E if a+b<n//2 and a+b+j<=n//2 else U).append(row)
    for p in range(n+1):
        for q in range(min(p,n-p)+1):
            cuts=sorted({p,n-q}|{t for t in range(p,n-q+1)
                                   if (t-p)%2==0 or (t-n-q)%2==0})
            row=Counter()
            for u,v in zip(cuts,cuts[1:]):
                w=u+v
                row[cell((w+2*p)//4,(w-2*p)//4,
                         (2*n-w+2*q)//4,(2*n-w-2*q)//4)]+=v-u
            row[len(keys)]=-n
            M.append(row); offsets.append((p,q))
    A,B,C=map(matrix,(E,U,M))
    variants=[('all',lambda p,q:True),('origin only',lambda p,q:p==0),
              ('axes only',lambda p,q:q==0),('diagonal only',lambda p,q:p==q),
              ('p+q<=n/3',lambda p,q:3*(p+q)<=n),
              ('p+q<=n/2',lambda p,q:2*(p+q)<=n),
              ('p+q>=n/4',lambda p,q:4*(p+q)>=n)]
    for name,pred in variants:
        sel=[i for i,o in enumerate(offsets) if pred(*o)]
        res=linprog([0]*len(keys)+[1],A_ub=vstack([B,C[sel,:]]),
                    b_ub=[n]*len(U)+[0]*len(sel),A_eq=A,b_eq=[n]*len(E),
                    bounds=(0,None),method='highs',options={'time_limit':25})
        if not res.success: print(name,res.message); continue
        print(n,name,'cap',F(float(res.fun)).limit_denominator(10**6),flush=True)
        if name=='all':
            weights=-n*res.ineqlin.marginals[len(U):]
            nz=[(p,q,F(float(w)).limit_denominator(10000)) for (p,q),w in
                zip(offsets,weights) if w>1.e-7]
            print('nonzero midpoint multipliers',len(nz),
                  'by p+q',sorted({p+q for p,q,w in nz}),
                  'by p',sorted({p for p,q,w in nz}),flush=True)
            print('largest multipliers',sorted(nz,key=lambda t:-t[2])[:16],flush=True)

for n in (16,30,40):
    investigate(n)
```
