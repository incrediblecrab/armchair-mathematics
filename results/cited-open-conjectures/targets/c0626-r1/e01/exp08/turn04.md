```python
import itertools as it
from collections import Counter
import numpy as np

# C9^4 + C3: exhaust the restrictions of F to one long source axis
# together with 3G. The unknown lifts of the OTHER columns drop out.
X = np.array(list(it.product(range(3), repeat=4)), dtype=np.int16)
stride = np.array([27,9,3,1])
idx = np.arange(81)
weight = X.sum(axis=1)
negweight = ((-X)%3).sum(axis=1)
perms = list(it.permutations(range(4)))
parities = [(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
            for p in perms]
permcode = np.array([X[:,p] @ stride for p in perms])
def image(C):
    return ((X @ X[C]) % 3) @ stride

choices = it.combinations(range(1,81),4)
orbits = Counter()
while batch := list(it.islice(choices,2048)):
    C = np.array(batch)
    P = X[C]
    det = sum(s*np.prod(P[:,np.arange(4),p],axis=1,dtype=np.int32)
              for p,s in zip(perms,parities))
    C = C[det%3 != 0]
    if not len(C):
        continue
    Z = image(C)
    bad = C[~(weight+negweight[Z] == 12).any(axis=1)]
    if not len(bad):
        continue
    K = np.sort(permcode[:,bad],axis=-1) @ np.array([81**3,81**2,81,1])
    orbits.update(map(int,K.min(axis=0)))
assert sum(orbits.values()) == 51696
print("seedless mod-3 target/source permutation orbits:",len(orbits),flush=True)

def heights(x,t):
    return (x.sum(axis=-1)+t, ((x-1)%9).sum(axis=-1)+(t-1)%3+1)

# Precompute the height pairs at all 81 possible output high-digit shifts
# and all 81 choices in 3G. Use the actual indexed-length exchange condition.
plus = ((X[:,None]+X[None,:])%3) @ stride
E = np.eye(4,dtype=np.int16)
hx = {(j,b):heights(3*X+b*E[j],0) for j in range(4) for b in (1,2)}
hy = {(r,t):heights(X[r]+3*X,t) for r in idx for t in range(3)}

def choices_for_column(C,Z,j):
    col = X[C[j]]
    options = np.ones((3,81),dtype=bool)
    for b in (1,2):
        residue = int(((b*col)%3) @ stride)
        carry = (((b*col)//3+b*X)%3) @ stride
        ids = plus[carry[:,None],Z]
        u,v = hx[j,b]
        for c in range(3):
            a,d = hy[residue,(b*c)%3]
            a,d = a[ids],d[ids]
            options[c] &= ~((abs(u-a)==1)|(abs(u-d)==1)|
                            (abs(v-a)==1)|(abs(v-d)==1)).any(axis=1)
    return options

hist = Counter()
surviving = []
possible_long_lifts = 0
for key,w in orbits.items():
    C = np.array([(key//81**i)%81 for i in (3,2,1,0)])
    Z = image(C)
    counts = []
    for j in range(4):
        count = int(choices_for_column(C,Z,j).sum())
        counts.append(count)
        if count == 0:
            break
    if counts[-1] == 0:
        hist[len(counts)] += w
    else:
        ways = int(np.prod(counts,dtype=object))
        possible_long_lifts += w*ways
        surviving.append((key,w,counts))
print("D=35 |UV|=70 target=36; rejected mod-3 source-unordered matrices",
      "by first obstructing column:",sorted(hist.items()))
print("surviving mod-3 orbits:",len(surviving),
      "weighted:",sum(w for _,w,_ in surviving))
print("remaining full mod-9 long-column assignments (including short components),",
      "source-unordered:",possible_long_lifts,
      "before the 162 choices for the short column")
if surviving:
    print("first ten survivors (base-81 key, orbit size, allowed lifts per axis):",
          sorted(surviving)[:10])
```
