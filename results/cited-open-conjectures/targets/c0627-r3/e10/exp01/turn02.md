```python
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict
from math import comb, prod
import numpy as np

# Broaden the split-prefix family to arbitrary height multisets in each fibre.
U = (1, 2, 4, 3, 5, 6, 7)
P = np.array([[(u >> i) & 1 for i in range(3)] for u in U], dtype=np.int16)
m = (3, 3, 3, 4, 4, 4, 4)
H = {n: [x for x in combinations_with_replacement(range(5), n) if sum(x)%5 == 0]
     for n in (3, 4)}
def widths(x):
    A = [{0}] + [set() for _ in x]
    for g in x:
        for i in range(len(x), 0, -1):
            A[i].update((v+g)%5 for v in A[i-1])
    return tuple(len(a)-1 for a in A)
types = {n: Counter(map(widths, H[n])) for n in H}
print("centred fibre width profiles and multiplicities", types, flush=True)

W3 = np.array(list(product(range(5), repeat=3)), dtype=np.int16)
dirs3 = [v for v in W3 if next((a for a in v if a), 0) == 1]
planes = np.array([np.flatnonzero(W3 @ v % 5 == 0) for v in dirs3])
pats = np.array(list(product(*(range(n+1) for n in m))), dtype=np.int16)
s = pats.sum(axis=1)
ix = (s >= 6) & (s <= 12)
pats, s = pats[ix], s[ix]
pv = ((pats @ P) % 5) @ np.array([25,5,1], dtype=np.int16)
keys = (s-6)*125 + pv
parts = [[(np.array(w, dtype=np.int8)[pats[:,i]], cnt, int(max(w)>0))
          for w,cnt in types[n].items()] for i,n in enumerate(m)]
total = Counter()
res = Counter()
def classify(i, score, mult, splits):
    if i < 7:
        for width,c,nonflat in parts[i]:
            classify(i+1, score+width, mult*c, splits+nonflat)
        return
    total[splits] += mult*25
    # For fixed fibre counts the height sumset is full whenever the sum
    # of the widths is >=4 (Cauchy-Davenport in C5).
    hit = np.bincount(keys[score>=4], minlength=7*125).reshape(7,125)>0
    if not hit.all(axis=1).any() and not hit[4,planes].all(axis=1).any():
        res[splits] += mult*25
classify(0, 0, 1, 0)
assert sum(total.values()) == 25*7**3*14**4
print("all normalized assignments by #nonconstant fibres", sorted(total.items()))
print("not excluded by widths alone", sorted(res.items()), flush=True)

# Exact indexed DP for every choice with at most one nonconstant fibre.
# Means at prefixes 1,2,4,7 are zero by affine shear; the remaining
# means at 3,5,6 sum to zero. Test all 25 possibilities, no quotient by scaling.
V = np.array(list(product(range(5), repeat=4)),dtype=np.int16)
weights = np.array([125,25,5,1],dtype=np.int16)
sub = ((V[None,:,:] - V[:,None,:]) % 5) @ weights
dirs = [v for v in V if next((a for a in v if a), 0) == 1]
kern = np.array([np.flatnonzero(V @ v % 5 == 0) for v in dirs])
def test(hs):
    B = [int(p @ weights[:3])+h for p,heights in zip(P,hs) for h in heights]
    D = np.zeros((17,625),dtype=np.int64)
    D[0,0] = 1
    for i,g in enumerate(B):
        n = min(i+1,16)
        D[1:n+1] += D[:n][:,sub[g]]
    assert D[5,0] == 0 and not (V[B].sum(axis=0)%5).any()
    assert D[10].sum() == comb(25,10)
    for j in range(1,12):
        if D[5+j].min():
            return ("full",j), int(D[5+j].min())
    minima = D[10,kern].min(axis=1)
    if minima.max():
        return ("kernel",), int(minima.max())
    return ("residual",), int((D[6]==0).sum())

hist = Counter()
mins = {}
left = []
base = [tuple([0]*n) for n in m]
for i in [-1]+list(range(7)):
    shapes = [()] if i == -1 else H[m[i]][1:]
    if i >= 0:
        assert H[m[i]][0] == base[i]
    for shape,x,y in product(shapes,range(5),range(5)):
        means = (0,0,0,x,y,(-x-y)%5,0)
        hs = [tuple((a+b)%5 for a in (shape if t==i else base[t]))
              for t,b in enumerate(means)]
        cert, val = test(hs)
        key = (int(i>=0),) + cert
        hist[key] += 1
        mins[key] = min(mins.get(key,val),val)
        if cert == ("residual",):
            left.append((i,shape,x,y,val))
print("at most one split: exact screen histogram", dict(hist))
print("least certificate minima", mins)
print("residual count and first 30", len(left), left[:30])
```
