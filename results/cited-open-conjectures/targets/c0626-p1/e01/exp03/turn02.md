```python
from itertools import combinations_with_replacement
from collections import Counter

def completions(r,q,s,z):
    b = ((s-sum(z))*pow(r-2,-1,q)) % q
    d = sorted(((-b-x)%q for x in z),reverse=True)
    total = sum(d)
    top = [0]
    for x in d:
        top.append(top[-1]+x)
    pos = sum(x>0 for x in d)
    for B in range(b,r*(q-1)+1,q):
        h, rem = divmod(2*B+total+s-r*q,q)
        assert not rem
        if 0<=h<=pos and h*q-top[h]<=B<=r*(q-1)-total+top[h]:
            return True
    return False

# Sorting the coordinates loses no information by symmetry of the core.
# Every 0<=z_i<=s with sum(z)>=s is realizable by s nonzero binary rows:
# distribute each column's ones cyclically across the rows, without a gap.
for r,exps in [(3,(8,16,32,64)),(5,(16,32,64)),(7,(16,32))]:
    for q in exps:
        holes = Counter()
        unusual = []
        balanced_filled = 0
        shapes = 0
        for s in range(2*r):
            for z in combinations_with_replacement(range(s+1),r):
                if sum(z)<s:
                    continue
                shapes += 1
                filled = completions(r,q,s,z)
                balanced = all(2*x==s for x in z)
                if filled and balanced:
                    balanced_filled += 1
                if not filled:
                    holes[s] += 1
                    if not balanced and len(unusual)<12:
                        unusual.append((s,z))
        print((r,q),"shapes",shapes,"holes by s",dict(holes),
              "balanced but filled",balanced_filled,
              "first nonbalanced holes",unusual,flush=True)
```
