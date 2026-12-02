```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q

N=14
def edge(i,j): return 3 <= (i-j)%N <= 11
pairs=list(combinations(range(N),2))
def image(s,a,d): return tuple(sorted((a+d*i)%N for i in s))
patterns={}
for mask in range(1,1<<N):
    s=tuple(i for i in range(N) if mask>>i&1)
    k=len(s)
    e=sum(edge(i,j) for i,j in combinations(s,2))
    if 128*e<=45*k*k: continue
    rep=min(image(s,a,d) for a in range(N) for d in (-1,1))
    patterns[rep]=patterns.get(rep,0)+1
print("supports with limiting density >45/64:",sum(patterns.values()),
      "orbits:",len(patterns))
arcs=[]
for cuts in combinations(range(N),4):
    p=[tuple((a+j)%N for j in range((b-a)%N))
       for a,b in zip(cuts,cuts[1:]+cuts[:1])]
    if max(map(len,p))<=5: arcs.append((cuts,p))
print("arc partitions of max length 5:",len(arcs))
hist=Counter()
difficult=[]
for s,mult in patterns.items():
    h=set(s)
    k=len(s)
    e=sum(edge(i,j) for i,j in combinations(s,2))
    den=Q(2*e,k*k)
    # Mixing a uniform vector with the uniform distribution on the heavy
    # support gives density 9/14 + alpha^2*(den-9/14), alpha=k*(t-1)/n.
    def density(t):
        return Q(9,14)+Q(k*(t-1),14+k*(t-1))**2*(den-Q(9,14))
    t=2
    while density(t)<=Q(45,64): t+=1
    # Prefer an arc partition that properly colors all heavy cells and
    # contains at least one heavy cell in each part.
    ok=[]
    for cuts,p in arcs:
        counts=tuple(len(h.intersection(part)) for part in p)
        if min(counts)==0 or any(edge(i,j) for part in p for i,j in combinations(h.intersection(part),2)):continue
        ok.append((max(counts)-min(counts),cuts,counts))
    hist[(k,den,t,bool(ok))]+=1
    if not ok: difficult.append(s)
for key,val in sorted(hist.items()): print(key,val)
print("supports with no candidate arc proper on the heavy cells:",difficult[:15])
```
