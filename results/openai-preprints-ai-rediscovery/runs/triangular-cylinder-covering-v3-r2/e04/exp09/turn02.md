```python
# Strengthen the overlay test: weight the localized volume inequalities before
# charging each shared base atom, so that one line must realize all its charges.
# Refine by the planes n*lambda_i = integer. Minimize the midpoint line cap
# subject to unit edge caps and total weighted mass exactly 3V/2.
import itertools, math
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def solve(n):
    keys = [a for a in itertools.combinations_with_replacement(range(n),4)
            if 1 <= n-sum(a) <= 3]
    idx = {a:i for i,a in enumerate(keys)}
    N = len(keys)
    def col(*a): return idx[tuple(sorted(a))]
    mass = []
    for a in keys:
        multiplicity = 24 // math.prod(math.factorial(k) for k in Counter(a).values())
        mass.append(multiplicity * (4 if n-sum(a)==2 else 1))
    assert sum(mass) == n**3
    rows, rhs = [], []
    # With the fixed coordinates in bins a,b, the edge integral is affine
    # between successive integers in n*(lambda_2+lambda_3). Check sided limits.
    for a in range(n):
        for b in range(a,n-a):
            for j in range(3):
                L=n-a-b-j
                if L<=0: continue
                rows.append(Counter(col(i,L-1-i,a,b) for i in range(L)))
                rhs.append(n)
    # P=n*(lambda_0-lambda_1), Q=n*(lambda_2-lambda_3).
    # Breakpoints in t=n*(lambda_0+lambda_1) are congruent to
    # +/-P or n+/-Q modulo 2. Their order changes only on P,Q integer
    # or P+/-Q in n+2Z; all arrangement vertices have integer P,Q.
    for P in range(n+1):
        for Q in range(min(P,n-P)+1):
            cuts=sorted({P,n-Q} | {t for t in range(P,n-Q+1)
                                    if (t-P)%2==0 or (t-(n+Q))%2==0})
            row=Counter()
            for u,v in zip(cuts,cuts[1:]):
                w=u+v
                row[col((w+2*P)//4,(w-2*P)//4,
                        (2*n-w+2*Q)//4,(2*n-w-2*Q)//4)] += v-u
            row[N]=-n
            rows.append(row); rhs.append(0)
    A=lil_matrix((len(rows),N+1))
    for k,row in enumerate(rows):
        for i,c in row.items(): A[k,i]=c
    res=linprog([0]*N+[1],A_ub=A.tocsr(),b_ub=rhs,
                A_eq=[mass+[0]],b_eq=[3*n**3//2],bounds=(0,None),method="highs")
    print("n",n,"orbits",N,"success",res.success,
          "worst midpoint",res.fun,"target",math.sqrt(2))
    if res.success and res.fun < math.sqrt(2):
        from fractions import Fraction
        print("candidate",[(a,str(Fraction(float(x)).limit_denominator(10000)))
                           for a,x in zip(keys,res.x) if x>1e-8])
        return True

for n in (2,4,6,8,10,12,16,20,24,32):
    if solve(n): break
```
