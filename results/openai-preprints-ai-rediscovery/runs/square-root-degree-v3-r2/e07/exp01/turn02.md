```python
from math import comb
from itertools import product
from collections import Counter
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
sizes = [C(16,j) for j in range(9)]
T = sp.Matrix([[sum((-1)**i*C(d,i)*C(16-d,j-i) for i in range(j+1))
                for d in (1,3,5,7)] for j in range(9)])
B = sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()
L = T*B*sp.diag(sp.Rational(1,32),1,1,1)
den = int(sp.ilcm(*(sp.denom(q) for q in L)))
rows = [[int(q*den) for q in row] for row in L.tolist()]
profiles = []
for k,n0,n1,n2 in product((85,86),range(2),range(17),range(121)):
    v = [k,2*n0-1,2*n1-16,2*n2-120]
    N = [n0,n1,n2]
    for j in range(3,9):
        num = den*sizes[j]+sum(a*b for a,b in zip(rows[j],v))
        if num%(2*den) or not 0 <= num <= 2*den*sizes[j]: break
        N.append(num//(2*den))
    else: profiles.append((k,tuple(N)))

def partitions(n,hi=16):
    if n==0: yield ()
    for a in range(min(n,hi),0,-1):
        for t in partitions(n-a,a): yield (a,)+t

# For S_p1 × ... × S_pb the signed antipodal value is constant on each
# occupancy orbit. Enforce the EXACT possible weight-j cardinalities.
target=(0,14,105,463,1639,4353,7853,9136,6435)
passed=[]
for p in partitions(16):
    if all(a%2==0 for a in p): continue
    E=O=0
    reach=[1]*8
    for s in product(*(range(a+1) for a in p)):
        j=sum(s)
        if j==8: E+=1
        if j>=8: continue
        if j%2: O+=1
        else: E+=2
        w=1
        for a,b in zip(p,s): w*=C(a,b)
        reach[j] |= reach[j]<<w
    kept=[i for i,(k,N) in enumerate(profiles) if all((reach[j]>>N[j])&1 for j in range(8))]
    if kept: passed.append((E//2,O,p,kept))
print("profile count",len(profiles),"partitions surviving",len(passed))
by_id=Counter(i for E,O,p,kept in passed for i in kept)
print("profiles covered",len(by_id))
print("smallest exact quotients (even reps, odd reps, parts, profile count, first profiles as (k,N0,N1,N2))")
for E,O,p,kept in sorted(passed)[:30]:
    print(E,O,p,len(kept),[(profiles[i][0],*profiles[i][1][:3]) for i in kept[:5]])
print("smallest quotients retaining target")
print(sorted((E,O,p) for E,O,p,kept in passed if any(profiles[i][1]==target for i in kept))[:15])
```
