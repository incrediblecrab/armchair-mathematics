```python
import itertools, shutil, time
from collections import Counter
import numpy as np

start = time.monotonic()
n = 7
rho = np.arange(6, -1, -1, dtype=np.int64)
place = 8 ** np.arange(7, dtype=np.int64)
# Bits 0..4 store t-degree; the seven octal digits above them store b.
codes = np.array([32 * (rho @ place)], dtype=np.int64)
for i, j in itertools.combinations(range(7), 2):
    codes = np.concatenate((codes, codes + 32 * (place[j] - place[i]) + 1))
keys, counts = np.unique(codes, return_counts=True)
del codes
scores, idx = np.unique(keys >> 5, return_inverse=True)
B = (scores[:, None] // place) % 8
T = np.zeros((len(B), 22), dtype=np.int32)
T[idx, keys % 32] = counts
assert np.array_equal(T.sum(axis=0), [__import__('math').comb(21,k) for k in range(22)])

def schur(g):
    lam = np.cumsum((0,) + g[::-1])[::-1]
    E = B + lam
    sign = np.ones(len(E), dtype=np.int8)
    for i, j in itertools.combinations(range(7), 2):
        sign[E[:,i] == E[:,j]] = 0
        sign[E[:,i] < E[:,j]] *= -1
    keep = sign != 0
    A = np.sort(E[keep], axis=1)[:, ::-1] - rho
    assert A.min() >= 0
    shape, ix = np.unique(A @ (32 ** np.arange(6, -1, -1, dtype=np.int64)), return_inverse=True)
    S = np.zeros((len(shape), 22), dtype=np.int32)
    np.add.at(S, ix, sign[keep, None] * T[keep])
    return lam, shape, S

groups = Counter()
negwords = []
total_neg = 0
for g in itertools.product((2,3), repeat=6):
    lam, shape, S = schur(g)
    neg = S < 0
    degrees = tuple(map(int, np.flatnonzero(neg.any(axis=0))))
    groups[degrees] += 1
    total_neg += int(neg.sum())
    if degrees:
        word = ''.join(map(str,g))
        negwords.append(word)
        print(word, 'size',sum(lam), 'degrees', degrees, 'negative Schur entries',int(neg.sum()),'min',int(S.min()))
print('Tournament scores:',len(B),'negative Schur entries in all:',total_neg)
print('Degree-set histogram:',dict(groups))
print('Words still requiring monomial inversion:',len(negwords))
print('C++ compiler:',shutil.which('g++') or shutil.which('clang++'), 'elapsed seconds:',round(time.monotonic()-start,2))
```
