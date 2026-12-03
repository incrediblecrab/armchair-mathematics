```python
from itertools import product, permutations
from collections import defaultdict, Counter
import numpy as np

# Every compressed vertex of population A supplies tag-zero selections
# of all lengths 4j <= A-2: use only the bulk tag if there are at most
# two singletons; otherwise take all three singletons and 4j-3 bulk.
# A local 32-sum already suffices by the two-reserve argument.
def witnesses(q, cap):
    faces = defaultdict(list)
    for a,b,c,d in product(range(cap+1), repeat=4):
        h = a+b+c+d
        if h <= 3*q and h % q == 0:
            faces[h,(b+d)%q,(c+d)%q].append((a,b,c,d))
    return [u+v for (h,y,z),us in faces.items()
            for u in us for v in faces.get((3*q-h,-y%q,-z%q),())]

def cube_perms():
    return [tuple(sum(((v>>p[i])&1)<<i for i in range(3)) ^ f
                  for v in range(8)) for p in permutations(range(3))
            for f in range(8)]
perms = cube_perms()
def canon(a):
    return min(tuple(a[i] for i in p) for p in perms)

W = witnesses(8,7)
hit = np.zeros((8,)*8, dtype=np.bool_)
hit[tuple(np.array(W).T)] = True
for i in range(8):
    np.maximum.accumulate(hit,axis=i,out=hit)
mx = ~hit
for i in range(8):
    a,b = [slice(None)]*8,[slice(None)]*8
    a[i],b[i] = slice(None,-1),slice(1,None)
    mx[tuple(a)] &= hit[tuple(b)]
M = [tuple(map(int,a)) for a in np.argwhere(mx)]
# A vertex with no 32-sum has A<=33: from 34 terms over F2^2
# one can delete two with XOR equal to the total (if nonzero, at least
# one of the two pairs of tag types of that difference must be present).
eligible = [a for a in M if sum(4*x+5 for x in a)>=191]
orbits = sorted(set(map(canon,eligible)),key=lambda a:(-sum(a),a))
print("scaled 96-term witness vectors:",len(W))
print("maximal boxes avoiding this screen:",len(M),
      "eligible labeled boxes:",len(eligible),"eligible cube orbits:",len(orbits))
print("eligible orbit histogram by sum(cap):",sorted(Counter(map(sum,orbits)).items()))
print("first 40 eligible maximal boxes:",orbits[:40])
```
