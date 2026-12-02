```python
from itertools import combinations, permutations
from functools import cache
from collections import Counter
from math import gcd
import numpy as np

def rotations(w):
    return tuple(w[i:] + w[:i] for i in range(len(w)))

def necklaces(r):
    words = set()
    for I in combinations(range(12), r):
        w = tuple(int(i in I) for i in range(12))
        words.add(min(rotations(w)))
    return sorted(words)

# The rational span of all rotations is an ideal in Q[x]/(x^12-1).
# Positive weight supplies the trivial component; test the five others.
cyclo = [(1,1), (1,1,1), (1,0,1), (1,-1,1), (1,0,-1,0,1)]
def missing(w):
    mask = 0
    for i, f in enumerate(cyclo):
        a = list(w)
        while len(a) >= len(f):
            v = a[-1]
            for k in range(1, len(f)+1):
                a[-k] -= v*f[-k]
            a.pop()
        if not any(a):
            mask |= 1 << i
    return mask

@cache
def fold(w, j):
    s = tuple(sum(w[i::j]) for i in range(j))
    # Dropping the last coordinate identifies the difference lattice with Z^(j-1).
    return frozenset(v[:-1] for v in rotations(s))

@cache
def signed_perms(n):
    return tuple((p, (-1)**sum(p[i] > p[j] for i,j in combinations(range(n),2)))
                 for p in permutations(range(n)))

def dets(A):
    n = A.shape[1]
    out = np.zeros(len(A), dtype=np.int64)
    rows = np.arange(n)
    for p, sign in signed_perms(n):
        out += sign * A[:, rows, p].prod(axis=1)
    return out

@cache
def volume(points):
    X = np.array(sorted(points), dtype=np.int64)
    m, d = X.shape
    if d == 0:
        return 1
    if d == 1:
        return int(X[:,0].max() - X[:,0].min())

    # Enumerate supporting hyperplanes by integer cofactors. Here d<=5:
    # even 5! * 6^5 fits easily in int64.
    I = np.array(list(combinations(range(m), d)))
    D = X[I[:,1:]] - X[I[:,:1]]
    N = np.column_stack([(-1)**i * dets(np.delete(D, i, axis=2)) for i in range(d)])
    H = N @ X.T - (N * X[I[:,0]]).sum(axis=1)[:,None]
    support = np.any(N != 0, axis=1) & ((H.min(axis=1) >= 0) | (H.max(axis=1) <= 0))
    bits = 1 << np.arange(m)
    facets = tuple(map(int, np.unique((H[support] == 0) @ bits)))
    assert facets

    # Cone from the first point of each face to its facets not containing it.
    @cache
    def triang(face, dim):
        if face.bit_count() == dim+1:
            return (tuple(i for i in range(m) if face & (1 << i)),)
        apex = face & -face
        opposite = {face & f for f in facets if not (apex & f)} - {0}
        maximal = [s for s in opposite if not any(s != u and s & u == s for u in opposite)]
        assert maximal and dim > 0
        return tuple((apex.bit_length()-1,) + t for s in maximal for t in triang(s, dim-1))

    T = np.array(triang((1 << m)-1, d))
    det = dets(X[T[:,1:]] - X[T[:,:1]])
    assert np.all(det != 0)
    return int(np.abs(det).sum())

def word(w):
    return ''.join(map(str,w))

for r in (4,6,1,2,3,5):  # complements cover weights 7 through 11
    W = necklaces(r)
    masks = {w: missing(w) for w in W}
    hist = Counter()
    witnesses = {}
    negative = []
    for a,b in combinations(W,2):
        if masks[a] & masks[b]:
            continue
        F = tuple(gcd(12//j,r) * volume(fold(a,j) | fold(b,j)) for j in (1,2,3,6))
        gap = F[3] - F[2] - F[1] + F[0]
        assert gap % 6 == 0
        h = gap//6
        hist[h] += 1
        witnesses.setdefault(h, (word(a),word(b),F))
        if h < 0:
            negative.append((word(a),word(b),F,h))
    print("r",r,"necklaces",len(W),"distinct pairs",len(W)*(len(W)-1)//2,
          "dim11",sum(hist.values()),"negative",len(negative),"zero",hist[0],flush=True)
    if hist:
        print("size-six orbit count range",(min(hist),max(hist)),
              "minimizers",hist[min(hist)],"first minimum",witnesses[min(hist)],flush=True)
    if negative:
        print("negative examples (at most 10)",negative[:10],flush=True)
```
