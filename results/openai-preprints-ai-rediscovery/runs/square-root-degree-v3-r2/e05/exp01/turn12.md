```python
from math import comb
from fractions import Fraction
from itertools import product
from collections import Counter

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

# Check the other center orientation for the same disjoint-pattern gate.
# Reflecting z and all peripherals, or aligning just z in the objective,
# leaves a second score: -1 + sum_b (4-b) M_b/32.
# In a minimum-arity counterexample every positive-score term has b<=3.
# An equal fold loses >= score-116. Summing over all pairs bounds the arity.
def profiles():
    cap=[1,13,65,119] # also checked by the biased packing inequality below
    for b in range(1,4):
        assert Fraction(7**7,b**b*(7-b)**(7-b)) < cap[b]+1
    # Delete whole patterns until removal of one minimum-score pattern loses.
    # This preserves minimum arity of a counterexample (unused bits can be discarded).
    for z,v,e,t in product(*(range(1+m) for m in cap)):
        M=(z,v,e,t)
        s=sum((4-b)*m for b,m in enumerate(M))
        if not (117<=s<117+min((4-b for b,m in enumerate(M) if m),default=0)):continue
        L=-63*z-12*v+7*e+6*t
        if L<=0:continue
        n=7
        while C(n+1,2)*(s-116)<=L:n+=1
        if C(n,2)*(s-116)>L:continue
        if all(sum(m*C(n-7,j-b) for b,m in enumerate(M))<=C(n,j) for j in range(n+1)):
            yield n,M

R=list(profiles())
print("counterprofiles surviving at their maximal arity",len(R))
print("arity distribution",sorted(Counter(n for n,M in R).items()))
print("3-positive-pattern multiplicity range", (min(M[3] for n,M in R),max(M[3] for n,M in R)) if R else None)
print("examples",R[:15])
# The positive-center exclusion already rules out profiles whose patterns
# with b<=2 alone attain score 53.
R=[(n,M) for n,M in R if 3*M[0]+2*M[1]+M[2]<=52]
print("after original-orientation exclusion",len(R))
print("extreme by count of 3-positive patterns",sorted(R,key=lambda x:x[1][3])[:5],sorted(R,key=lambda x:-x[1][3])[:5])
```
