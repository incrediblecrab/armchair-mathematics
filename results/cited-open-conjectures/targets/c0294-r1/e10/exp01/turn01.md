```python
from itertools import combinations_with_replacement, product
from math import comb
from fractions import Fraction

w = (0, 1, 4, 11, 22, 35, 34)
den = comb(11, 3)**4
def numerator(a):
    p = [1]
    for b in a:
        q = [comb(b,j)*comb(11-b,3-j) for j in range(4)]
        h = [0]*(len(p)+3)
        for i,v in enumerate(p):
            for j,u in enumerate(q):
                h[i+j] += v*u
        p = h
    assert sum(p) == den
    return sum(v*w[abs(i-6)] for i,v in enumerate(p))

scores = [(numerator(a), a) for a in combinations_with_replacement(range(12),4) if sum(a)==22]
best = max(s for s,a in scores)
print("root profiles", len(scores), "maximizers", [a for s,a in scores if s==best],
      "numerator/denominator", best, den, "total mean bound", Fraction(15*best,den),
      "margin", Fraction(40*den-15*best,den), "runner-up", sorted(scores,reverse=True)[1])

# A source side of size t after two deletions has total original
# indegree <= internal edges + 2t. A sink gives the reversed inequality.
# Check the smaller side; it has at most six vertices.
for h in ((12,1,0),(8,2,0),(4,3,0),(0,4,0),(5,0,1),(1,1,1)):
    profiles = []
    for pos in product(*(range(n+1) for n in h)):
        x = [4] + [0]*(14-sum(h))
        for i,(n,b) in enumerate(zip(h,pos),1):
            x += [i]*b + [-i]*(n-b)
        if sum(x)==0:
            profiles.append(sorted(x))
    possible = {}
    for t in range(1,7):
        bound = 6*t - comb(t,2) + max(0,t-5) - 2*t
        possible[t] = sum(max(-sum(x[:t]),sum(x[-t:]))>=bound for x in profiles)
    print("histogram",h,"signed profiles",len(profiles),"possible small sides",possible)
```
