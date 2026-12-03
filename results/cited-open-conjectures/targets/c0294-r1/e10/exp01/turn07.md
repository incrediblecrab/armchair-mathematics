```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb

w = (0,1,4,11,22,35,34)
# Turn 6 left only 24 older profiles, all with max |x| <= 3,
# and all requiring a five-vertex end of absolute score sum >= 10.
profiles = [x for x in combinations_with_replacement(range(-3,4),15)
            if sum(x)==0 and sum(w[abs(i)] for i in x)<40
            and max(sum(x[-5:]),-sum(x[:5]))>=10]
assert len(profiles)==24

# Apply the reported k-strong Hamiltonicity criterion with k=3.
# Non-3-connectivity yields a partition A,B,Z with |Z|=2, A,B
# nonempty and every present A-B arc going A->B. Smaller separators
# may be enlarged while keeping one vertex in each of A and B.
def internal(q):
    return comb(sum(q),2)-sum(comb(v,2) for v in q)
def cross(p,q):
    return sum(p)*sum(q)-sum(v*u for v,u in zip(p,q))
cuts=set()
for z in ((2,0,0,0,0),(1,1,0,0,0)):
    for a in product(*(range(4-i) for i in z)):
        b=tuple(3-i-j for i,j in zip(z,a))
        s,t=sum(a),sum(b)
        if not s*t: continue
        # Original indegree summed on A and outdegree summed on B.
        lo=6*s-internal(a)-cross(a,z)
        hi=internal(b)+cross(b,z)-6*t
        cuts.add((s,t,lo,hi))
survivors=[]
for x in profiles:
    possible=sorted((s,t,lo,hi) for s,t,lo,hi in cuts
                    if sum(x[-s:])>=lo and sum(x[:t])<=hi)
    if possible:
        survivors.append(x)
        print("cut survivor",x,possible[:12])
print("five-end profiles",len(profiles),"cut inequalities",len(cuts),
      "potentially not 3-strong",len(survivors))

# Check the same cut certificate independent of weights: minimum
# squared score compatible with any two-deletion cut of each size.
# For fixed group sum, equalize integral entries to minimize squares.
def sq(n,h):
    q,r=divmod(h,n)
    return (n-r)*q*q+r*(q+1)**2
for t0 in range(1,7):
    best=min(sq(s,A)+sq(t,B)+sq(2,-A-B)
             for s,t,lo,hi in cuts if min(s,t)==t0
             for A in range(max(lo,-3*s),3*s+1)
             for B in range(-3*t,min(hi,3*t)+1)
             if abs(A+B)<=6) if any(
                 min(s,t)==t0 and lo<=3*s and hi>=-3*t
                 and max(lo,-3*s)-3*t<=6 and 3*s+min(hi,3*t)>=-6
                 for s,t,lo,hi in cuts) else None
    print("smaller cut side",t0,"minimum squared-score lower bound for |x|<=3",best)
```
