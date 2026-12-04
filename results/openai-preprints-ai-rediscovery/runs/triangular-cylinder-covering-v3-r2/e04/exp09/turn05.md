```python
# Which shared long-chord constraints obstruct smaller midpoint caps?
# Fit a simultaneous *fractional cover* in the continuum: edge prices on
# long chords are initially free (perturbing a sharp 1/3 long-edge cover),
# and nonnegative elsewhere. Midpoint prices are nonnegative. Constant
# bins give a rigorous cellwise inequality by testing joint support.
import itertools, math, time
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction as F

# The arrangement for offset bins consists of lambda_i=k/n and
# lambda_i-lambda_j=k/n. In each coarse barycentric cell write
# n*lambda_i=a_i+f_i. Order the f_i. Every ordering with sum f_i
# equal to 1,2,3 is realizable (perturb a common fractional value).
def solve(n):
    keys={}
    cost=[]
    def var(kind,a,b):
        if a>b: a,b=b,a
        key=(kind,a,b)
        if key not in keys:
            keys[key]=len(keys)
            # chart area in units 1/n^2 times permutation multiplicities.
            # Edge chart has shadow area 1/2, physical A_min. Midpoint
            # chart has shadow area 2, physical sqrt(2)*A_min.
            area=(1 if a+b<n-1 else .5)*(1 if a==b else 2)
            cost.append(area*(12 if kind=='e' else 6*math.sqrt(2)))
        return keys[key]
    perms=list(itertools.permutations(range(4)))
    rows=set()
    pairs=[(0,1,2,3),(0,2,1,3),(0,3,1,2)]
    for a in itertools.combinations_with_replacement(range(n),4):
        if not n-3<=sum(a)<n: continue
        edge=[var('e',a[i],a[j]) for i,j in itertools.combinations(range(4),2)]
        for p in perms:
            def diff(i,j):
                return abs(4*(a[i]-a[j])+p[i]-p[j])//4
            mid=[var('m',diff(i,j),diff(k,l)) for i,j,k,l in pairs]
            rows.add(tuple(sorted(edge+mid)))
    I,J,V=[],[],[]
    for i,r in enumerate(rows):
        for j,c in Counter(r).items(): I.append(i); J.append(j); V.append(-c)
    A=coo_matrix((V,(I,J)),shape=(len(rows),len(keys))).tocsr()
    res=linprog(np.array(cost)/n**2,A_ub=A,b_ub=-np.ones(len(rows)),bounds=(0,None),
                method='highs',options={'time_limit':30})
    print('n',n,'orbits',len(rows),'fractional cost / A_min',res.fun,flush=True)
    if res.success and n in (8,16):
        for kind in ('e','m'):
            print(kind,[(a,b,str(F(float(res.x[j])).limit_denominator(500)))
                        for (k,a,b),j in sorted(keys.items()) if k==kind and res.x[j]>1.e-7])
    if res.success and res.fun<.5-1.e-8:
        x=[F(float(z)).limit_denominator(10**6) for z in res.x]
        low=min(sum(x[j] for j in r) for r in rows)
        E,M=[sum(F(1 if a+b<n-1 else 1,1 if a+b<n-1 else 2)*
                 (1 if a==b else 2)*x[j]*(12 if k=='e' else 6)
                 for (k,a,b),j in keys.items() if k==kind)/n**2/low for kind in ('e','m')]
        print('exact pointwise cost / A_min',E,'+',M,'sqrt(2)',
              'strict?', E<F(1,2) and 2*M*M<(F(1,2)-E)**2)
        return True
for n in (4,8,12,16,24,32):
    if solve(n): break
```
