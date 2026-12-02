```python
# Small-cardinality pinned certificate. Encode the 16 witnesses of the
# counted X by five Boolean truth tables. The covering LP has only 65
# ordered-comparability constraints before symmetry reduction.
from collections import Counter
from itertools import permutations
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

X=15
ts=list(range(16))
cells=[[sum(1<<t for t in ts if t&I==v) for v in ts if v&I==v] for I in ts]
pairs=[(t,u) for t in ts for u in ts if t!=u and t&u==t]
ptype=lambda t,u:(t.bit_count(),u.bit_count())
types=sorted({ptype(t,u) for t,u in pairs})
pms=[[sum(1<<p[j] for j in range(4) if x>>j&1) for x in ts] for p in permutations(range(4))]
seen=set();rows=[];cost=[];shapes=[]
w=[252,224,189,144,42]
for f in range(65536):
    if f in seen:continue
    seen.update(sum(1<<pm[t] for t in ts if f>>t&1) for pm in pms)
    # A Boolean outside column forces I union {p} to be shattered iff it
    # takes both values in every cell t|I. These sets are distinct across p.
    h=[0]*4
    for I in ts:
        if I.bit_count()<4 and all((f&m) not in (0,m) for m in cells[I]):
            h[I.bit_count()]+=1
    cov=Counter(ptype(t,u) for t,u in pairs if f>>t&1 and not f>>u&1)
    rows.append([cov[a] for a in types]+[int(not(f&1)),int(bool(f>>15&1))])
    cost.append(sum(w[i+1]*v for i,v in enumerate(h)))
    shapes.append((f,h))
M=np.array(rows,np.int64).T
obj=np.array(cost,np.int64)
# For the full- and empty-trace witnesses f(15) must be nonempty and
# f(0) must be proper. Pin their sizes i and j, and intersection c, by
# fixing the multiplicities of all four endpoint-bit pairs.
ep=np.array([[(f&1)*2+(f>>15&1)==e for f,h in shapes] for e in range(4)],np.int64)
P=M[:len(types)]
rhs=np.array([sum(ptype(t,u)==a for t,u in pairs) for a in types],np.int64)
base=sum(comb(4,r)*w[r] for r in range(5))
print("one-column orbits",len(rows),"strict comparisons",len(pairs),"X-only weight",base,flush=True)
ans={}
for i in range(1,5):
    for j in range(1,5):
        for c in range(max(0,i+j-5),min(i,j-1)+1):
            # f(0) is B; f(15) is A\X. Endpoints of the chosen graph can
            # be exactly the two pins since their X-traces differ.
            erhs=np.array([5-i-j+c,i-c,j-c,c],np.int64)
            fit=linprog(obj,A_ub=-P,b_ub=-rhs,A_eq=ep,b_eq=erhs,bounds=(0,5),method="highs")
            assert fit.success
            den=10**7
            y=np.maximum(0,np.rint(-fit.ineqlin.marginals*den)).astype(np.int64)
            z=np.rint(fit.eqlin.marginals*den).astype(np.int64)
            rem=den*obj-P.T@y-ep.T@z
            low=int(rhs@y+erhs@z)+5*sum(min(int(v),0) for v in rem)
            val=Fraction(low,den)+base
            # At least 3 distinct outside columns vary along a maximal
            # X-chain. Their five distinct ordered output masks shatter
            # at least 5 sets (Sauer, with no dimension assumption).
            # If only 3 singleton outputs vary this forces another pair.
            # Do NOT add this unconditional pair to the LP cost when 4 or
            # 5 coordinates vary: the LP already charges those singletons.
            ceil=-(-val.numerator//val.denominator)
            ans[i,j,c]=(str(val),ceil//252+1)
print("pin: (certified effective rank weight lower bound, necessary |H| for score >=1)")
for k,v in ans.items(): print(k,v)
print("every violating family needs at least",min(v[1] for v in ans.values()),"members")
```
