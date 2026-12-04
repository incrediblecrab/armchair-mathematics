```python
from itertools import product
from collections import Counter
import numpy as np

n = 8
lam = np.array([5,3,2,1,0,0,0,0])
mu = np.array([4,3,0,0,0,0,0,0])
nu = np.array([7,5,3,2,1,0,0,0])
d = nu - lam

def slacks(l, a):
    row = a.cumsum(axis=1)
    col = a.cumsum(axis=0)
    # Column strictness: cells <= k below need cells < k or inner shape above.
    strict = l[:-1,None] - l[1:,None] + np.pad(row[:-1,:-1], ((0,0),(1,0))) - row[1:]
    # Reverse row word: all k+1 in this row are encountered before its k's.
    ballot = np.pad(col[:-1,:-1], ((1,0),(0,0))) - col[:,1:]
    return np.concatenate((l[:-1]-l[1:], l[-1:], a.ravel(), strict.ravel(), ballot.ravel()))

def twoletter(widths, ones):
    a = np.zeros((n,n),dtype=int)
    a[:,0] = ones
    a[:,1] = widths-a[:,0]
    return a

base = []
for x in product(*(range(int(v)+1) for v in d)):
    if sum(x) == mu[0]:
        a = twoletter(d,x)
        if min(slacks(lam,a)) >= 0:
            base.append(a)
Z = twoletter(2*d,[4,1,0,2,1,0,0,0])
sz = slacks(2*lam,Z)
assert min(sz) >= 0 and np.array_equal(Z.sum(axis=0),2*mu)
Y = np.array([slacks(lam,a) for a in base])
print("seed base one-counts:", [a[:5,0].tolist() for a in base])

keys, G = [], []
for p,q in product(range(9),repeat=2):
    for j in range(max(0,p+q-n),min(p,q)+1):
        l = (np.arange(n)<p).astype(int)
        a = np.zeros((n,n),dtype=int)
        rows = list(range(j))+list(range(p,p+q-j))
        a[rows,range(q)] = 1
        g = slacks(l,a)
        assert min(g)>=0
        keys.append((p,q,j))
        G.append(g)
G = np.array(G)

# If Z+2*Delta is valid, Q(-Delta) <= floor(Q(Z)/2) in
# every slack coordinate Q. Positivity also gives Q(-Delta) <= Q(Gsub).
# Any seed tableau meeting the componentwise minimum therefore survives.
hist = Counter()
remaining = []
for key,g in zip(keys,G):
    forced = np.minimum(g,sz//2)
    mask = (Y>=forced).all(axis=1)
    k = int(mask.sum())
    hist[k] += 1
    if k <= 3:
        remaining.append((key,k))
print("negative generators by guaranteed surviving seed count:",sorted(hist.items()))
print("not excluded by four guaranteed seeds:",remaining)
print("survivors using witness parity alone:",
      [base[i][:5,0].tolist() for i in range(len(base)) if (Y[i]>=sz//2).all()])
```
