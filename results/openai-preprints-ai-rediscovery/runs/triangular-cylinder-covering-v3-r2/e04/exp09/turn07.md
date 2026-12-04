```python
# Extract a rigorous near-half lower bound for the nine axes, not just
# a floating-point sharp-mass objective. Round all cell densities to
# integers, then recompute the mass and both global line caps exactly.
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial, prod, isqrt
from time import monotonic
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start=monotonic()
def certify(n,limit):
    keys=[a for a in combinations_with_replacement(range(n),4)
          if n-3<=sum(a)<n]
    ix={a:k for k,a in enumerate(keys)}
    N=len(keys)
    def cell(*a): return ix[tuple(sorted(a))]
    E=[]; U=[]; M=[]
    for a in range(n):
        for b in range(a,n-a):
            for j in range(3):
                L=n-a-b-j
                if L<=0: continue
                r=Counter(cell(i,L-1-i,a,b) for i in range(L))
                (E if a+b<n//2 and a+b+j<=n//2 else U).append(r)
    for p in range(n+1):
        for q in range(min(p,n-p)+1):
            cuts=sorted({p,n-q}|set(range(p,n-q+1,2))|
                        set(range(n-q,p-1,-2)))
            r=Counter()
            for u,v in zip(cuts,cuts[1:]):
                s=u+v
                r[cell((s+2*p)//4,(s-2*p)//4,
                       (2*n-s+2*q)//4,(2*n-s-2*q)//4)]+=v-u
            M.append(r)
    def mat(rows,midstart):
        I,J,V=[],[],[]
        for i,r in enumerate(rows):
            for j,v in r.items(): I.append(i); J.append(j); V.append(v)
            if i>=midstart: I.append(i); J.append(N); V.append(-n)
        return coo_matrix((V,(I,J)),shape=(len(rows),N+1)).tocsr()
    res=linprog([0]*N+[1],A_ub=mat(U+M,len(U)),b_ub=[n]*len(U)+[0]*len(M),
                A_eq=mat(E,len(E)),b_eq=[n]*len(E),bounds=(0,None),method='highs',
                options={'time_limit':limit})
    if not res.success:
        print(n,'no certificate from solver:',res.message,flush=True)
        return
    w=[max(0,round(float(z)*10**7)) for z in res.x[:N]]
    v=[(4 if sum(a)==n-2 else 1)*24//
       prod(factorial(k) for k in Counter(a).values()) for a in keys]
    assert sum(v)==n**3
    mass=sum(z*h for z,h in zip(w,v))
    def cap(rows): return max(sum(k*w[i] for i,k in r.items()) for r in rows)
    e,m=cap(E+U),cap(M)
    # mass/n^3 is the mean density, and e/n, m/n are caps in the two
    # chord parameters. The midpoint parameter has speed diameter/sqrt(2).
    # In half-budget units the lower bound is min(R,S*sqrt(2)).
    R=Fraction(2*mass,3*n*n*e)
    S=Fraction(2*mass,3*n*n*m)
    scale=10**8
    floorbound=min(int(scale*R),isqrt(2*(scale*S.numerator)**2)//S.denominator)
    assert Fraction(floorbound,scale)<=R
    assert Fraction(floorbound,scale)**2<=2*S*S
    print('n',n,'orbits',N,'nonzero',sum(z>0 for z in w),
          '(mass,edge,mid)',(mass,e,m),'rigorous fraction of half budget >=',
          Fraction(floorbound,scale),flush=True)

for n,limit in [(30,15),(54,65),(58,65),(62,65),(70,60)]:
    left=280-(monotonic()-start)
    if left<5: break
    certify(n,min(left,limit))
```
