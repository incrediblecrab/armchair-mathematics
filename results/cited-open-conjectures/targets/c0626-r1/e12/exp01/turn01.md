```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np
from sympy import Matrix

A = [(0, 0), (1, 0), (0, 1), (4, 4)]
V = set(product(range(5), repeat=2))
threeA = {tuple(sum(v[i] for v in t) % 5 for i in range(2))
          for t in combinations_with_replacement(A, 3)}
badQ = sorted(q for q in V if tuple(-x % 5 for x in q) not in threeA)
quads = [t for t in combinations(range(1, 8), 4) if t[0]^t[1]^t[2]^t[3] == 0]
H = np.array([[int(j in t) for j in range(1, 8)] for t in quads], dtype=np.int16)
I = np.array(Matrix(H.tolist()).inv_mod(5)).astype(np.int16)
assert np.array_equal(H @ H.T, 2*np.eye(7, dtype=int)+2)
assert np.array_equal(H @ I % 5, np.eye(7, dtype=int))
assert len(badQ) == 6
qvals = np.array(badQ, dtype=np.int16)
sites = np.array([5*x+y for x,y in A])
stat = Counter()
patterns = Counter()
examples = {}
for head in product(range(6), repeat=2):
    ix = np.array([head+tail for tail in product(range(6), repeat=5)])
    q = qvals[ix]
    s = I @ q % 5
    assert np.array_equal(H @ s % 5, q)
    d = 2*s % 5
    ids = 5*d[:,:,0]+d[:,:,1]
    matches = ids[:,:,None] == sites
    freq = matches.sum(axis=1)
    for n,c in zip(*np.unique((freq>0).sum(axis=1), return_counts=True)):
        stat[int(n)] += int(c)
    for row in np.flatnonzero((freq>0).sum(axis=1)>=3):
        key = tuple(map(int,freq[row]))
        patterns[key] += 1
        examples.setdefault(key,s[row].tolist())
print("A", A, "bad quadruple sums", badQ, "ordered quads", quads, "det H", Matrix(H.tolist()).det())
print("tuples by number of distinct eligible odd-supplied sites", sorted(stat.items()))
print("surviving eligibility patterns (counts, not pair allocations)", sorted(patterns.items()))
print("example per pattern", examples)
```
