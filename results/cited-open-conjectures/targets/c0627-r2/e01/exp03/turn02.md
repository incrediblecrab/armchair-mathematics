```python
import numpy as np
from itertools import product
from collections import Counter

# Round every capacity down in units f=q/3. A feasible 15-term
# selection on this grid lifts by multiplying all twelve counts by f.
# For q>=27 the rounded total is at least ceil((10*q-5-12*(f-1))/f)=19.
v = (-2, -1, 1, 2, 3)
shape = (3,)*12
indices = np.arange(3**12, dtype=np.int32)
X = np.array([(indices//3**j)%3 for j in reversed(range(12))], dtype=np.int8)
total = X.sum(axis=0)
zero = (total == 15)
for i,w in enumerate(v):
    zero &= (X[i]-X[i+5]+X[10]+w*X[11])%3 == 0
hit = zero.reshape(shape).copy()
for i in range(12):
    np.logical_or.accumulate(hit, axis=i, out=hit)

bad = ~hit.ravel() & (total>=19)
print("grid witnesses:", int(zero.sum()))
print("rounded total : all patterns, patterns without grid witness")
for n in range(19,25):
    sel = total==n
    print(n, int(sel.sum()), int((sel & bad).sum()))
print("residual (c,d) frequencies:", sorted(Counter(map(tuple,X[10:,bad].T.tolist())).items()))

# Inclusion-maximal failing grid boxes are sufficient to describe the
# entire unresolved region. Check maximality against one-copy increments.
maxbad = bad.copy()
for j in range(12):
    stride=3**(11-j)
    k=indices[(X[j]<2)&maxbad]
    maxbad[k] &= hit.ravel()[k+stride]
M = X[:,maxbad].T.tolist()
print("maximal boxes:",len(M),"by (c,d):",
      sorted(Counter(tuple(x[10:]) for x in M).items()))
for cd in sorted({tuple(x[10:]) for x in M}):
    print("sample maximal box, (+axes,-axes,c,d):",next(x for x in M if tuple(x[10:])==cd))
```
