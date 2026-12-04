```python
from itertools import combinations
from math import gcd
from collections import Counter
import sympy as sp

# Look for a vertex-transitive neutral base with a disjoint insertion cycle.
# A positive left and right nullvector and corank one allow a small positive
# perturbation of ONE old second to give an entrywise positive inverse.
stats = Counter()
candidates = []
for n in range(6, 33):
    for d in range(1, min(5, (n-1)//2)+1):
        for S0 in combinations(range(1,n), d):
            S = set(S0)
            if gcd(n,*S0) != 1 or any(n-a in S for a in S):
                continue
            reach = S | {(x+y)%n for x in S for y in S}
            if len(reach) != 2*d:
                continue
            stats["connected neutral circulants"] += 1
            for b in range(1,n):
                if b in S or n-b in S:
                    continue
                new = {(b+a)%n for a in S} - reach
                if len(new) != 1:
                    continue
                a = (next(iter(new))-b)%n
                g = gcd(n,a)
                if b % g == 0:
                    continue
                c = 1+int(b in reach)
                stats["disjoint cycles c="+str(c)] += 1
                if c != 1:
                    continue
                m = n//g
                if m > 10:
                    continue
                candidates.append((n,S0,b,a,m))
print(dict(stats))
print("first candidates", candidates[:20])
t = sp.symbols("t")
for n,S0,b,a,m in candidates:
    S = set(S0)
    seconds = {(j+k)%n for j in S for k in S}-S
    f = sum(t**j for j in S)-sum(t**j for j in seconds)
    nullity = sp.degree(sp.gcd(f,t**n-1),t)
    stats["c=1 corank "+str(nullity)] += 1
print("coranks",{k:v for k,v in stats.items() if "corank" in k})
```
