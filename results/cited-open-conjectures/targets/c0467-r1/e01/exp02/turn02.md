```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import gcd

def rotations(w):
    return tuple(w[i:] + w[:i] for i in range(len(w)))

def necklaces(r):
    return sorted({min(rotations(tuple(int(i in I) for i in range(12))))
                   for I in combinations(range(12), r)})

def missing(w):
    mask = 0
    for i, f in enumerate(((1,1), (1,1,1), (1,0,1), (1,-1,1), (1,0,-1,0,1))):
        a = list(w)
        while len(a) >= len(f):
            v = a[-1]
            for k in range(1, len(f) + 1):
                a[-k] -= v * f[-k]
            a.pop()
        if not any(a):
            mask |= 1 << i
    return mask

@cache
def fold(w, j):
    s = tuple(sum(w[i::j]) for i in range(j))
    return frozenset(v[:-1] for v in rotations(s))

def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def polygon(points, i, j):
    def turn(a, b, c):
        return (b[i]-a[i])*(c[j]-a[j]) - (b[j]-a[j])*(c[i]-a[i])
    def chain(seq):
        h = []
        for p in seq:
            while len(h) >= 2 and turn(h[-2], h[-1], p) <= 0:
                h.pop()
            h.append(p)
        return h[:-1]
    pts = sorted(points, key=lambda p: (p[i], p[j]))
    return chain(pts) + chain(reversed(pts))

@cache
def volume(points):
    X = sorted(points)
    d = len(X[0])
    if d == 0:
        return 1
    if d == 1:
        return X[-1][0] - X[0][0]
    if d == 2:
        h = polygon(X, 0, 1)
        return abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(h, h[1:]+h[:1])))
    assert d == 3
    facets = {}
    for a,b,c in combinations(X, 3):
        n = cross(sub(b,a), sub(c,a))
        if not any(n):
            continue
        signs = [dot(n,sub(p,a)) for p in X]
        if min(signs) < 0 < max(signs):
            continue
        face = tuple(p for p,s in zip(X,signs) if s == 0)
        if X[0] not in face:
            facets[face] = next(k for k in range(3) if n[k])
    vol = 0
    for face, k in facets.items():
        i,j = [u for u in range(3) if u != k]
        h = polygon(face, i, j)
        a = sub(h[0], X[0])
        for b,c in zip(h[1:],h[2:]):
            vol += abs(dot(a, cross(sub(b,X[0]), sub(c,X[0]))))
    return vol

# The only orbit size not covered by this run and the size-six screen
# is 12. Its forced multiplicity is that of a faithful complex character
# in phi[1], hence is automatically nonnegative whenever phi[t] is effective.
for r in (4,6,1,2,3,5):
    W = necklaces(r)
    masks = {w: missing(w) for w in W}
    hist = {d: Counter() for d in (2,3,4)}
    negative = []
    count = 0
    for a,b in combinations(W,2):
        if masks[a] & masks[b]:
            continue
        count += 1
        F1,F2,F3,F4 = [gcd(12//j,r)*volume(fold(a,j) | fold(b,j)) for j in (1,2,3,4)]
        gaps = (F2-F1,F3-F1,F4-F2)
        assert all(g % d == 0 for g,d in zip(gaps,(2,3,4)))
        for g,d in zip(gaps,(2,3,4)):
            hist[d][g//d] += 1
        if min(gaps) < 0:
            negative.append((''.join(map(str,a)), ''.join(map(str,b)), (F1,F2,F3,F4)))
    print("r", r, "dim11", count, "negative pairs", len(negative),
          "orbit size: (min, max, zero count)",
          {d:(min(h), max(h), h[0]) for d,h in hist.items() if h}, flush=True)
    if negative:
        print("first negative examples", negative[:15], flush=True)
```
