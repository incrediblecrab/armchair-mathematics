```python
from itertools import product, combinations
from functools import reduce, lru_cache
from fractions import Fraction as Q
from math import comb, gcd, prod
from collections import Counter
import numpy as np

def primitive(v):
    g = reduce(gcd, v, 0)
    if not g:
        return v
    s = 1 if next(x for x in v if x) > 0 else -1
    return tuple(s*x//g for x in v)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

# One interior representative per cell suffices: coefficients and supports
# depend only on the signs of the forms with normal (m_i - 2*j_i)_i.
def representatives(ms):
    k = len(ms)
    forms = {primitive(v) for v in product(*(range(-m,m+1,2) for m in ms))}
    if (0,)*k in forms:
        return
    if k == 2:
        cuts = sorted({Q(0), Q(1)} | {Q(-b,a) for a,b in forms if a and 0 < Q(-b,a) < 1})
        for l,h in zip(cuts,cuts[1:]):
            yield (l.numerator+h.numerator, l.denominator+h.denominator)
        return
    # Triangle 0 <= w1/w3 <= w2/w3 <= 1. Interior lines cross
    # an edge of every neighboring cell. Sample both sides of each segment.
    lines = {(1,0,0), (1,-1,0), (0,1,-1)}
    for a,b,c in forms:
        vals = (c,b+c,a+b+c)
        if min(vals) < 0 < max(vals):
            lines.add((a,b,c))
    vs = {l:set() for l in lines}
    for l,h in combinations(lines,2):
        v = primitive(cross(l,h))
        if v[2] > 0 and 0 <= v[0] <= v[1] <= v[2]:
            vs[l].add(v)
            vs[h].add(v)
    for l in lines:
        pts = sorted(vs[l], key=lambda v:(Q(v[0],v[2]),Q(v[1],v[2])))
        scale = 1 + max(abs(dot(f,l)) for f in forms | lines)
        for u,v in zip(pts,pts[1:]):
            base = tuple(scale*(a+b) for a,b in zip(u,v))
            for s in (-1,1):
                w = tuple(b+s*x for b,x in zip(base,l))
                if 0 < w[0] < w[1] < w[2]:
                    yield w

@lru_cache(None)
def transform(m):
    return np.array([[sum((-1)**i * comb(t,i)*comb(m-t,j-i)
                          for i in range(max(0,j-m+t),min(j,t)+1))
                      for j in range(m+1)] for t in range(m+1)],dtype=np.int64)

def certify(ms,F):
    k,N = len(ms),1<<sum(ms)
    num = [int(F[tuple(int(i==j) for j in range(k))])*ms[i] for i in range(k)]
    active = [i for i in range(k) if num[i]]
    assert all(num[i]>0 for i in active)
    A = sorted({tuple(int(s[i]) for i in active) for s in np.argwhere(F!=0)},
               key=sum,reverse=True)
    b = [num[i] for i in active]
    def good(Qnum,den):
        p = prod(Qnum)
        return p and sum(x*x*den*(p//y) for x,y in zip(b,Qnum)) <= N*N*p
    top = []
    for a in A:
        if good(a,1):
            return True
        if not any(all(i<=j for i,j in zip(a,c)) for c in top):
            top.append(a)
    for a,c in combinations(top,2):
        for t in (8,4,12,2,6,10,14,1,3,5,7,9,11,13,15):
            if good([t*x+(16-t)*y for x,y in zip(a,c)],16):
                return True
    return False

for k,limit in ((2,30),(3,12)):
    counts = Counter()
    unresolved = []
    for n in range(k,limit+1):
        for cuts in combinations(range(1,n),k-1):
            ms = tuple(y-x for x,y in zip((0,)+cuts,cuts+(n,)))
            dims = tuple(m+1 for m in ms)
            coords = np.array(list(product(*(range(m,-m-1,-2) for m in ms))),dtype=np.int64)
            seen = set()
            for w in representatives(ms):
                h = np.sign(coords @ w)
                assert np.all(h)
                key = np.packbits(h>0).tobytes()
                if key in seen:
                    continue
                seen.add(key)
                F = h.reshape(dims)
                for i,m in enumerate(ms):
                    F = np.moveaxis(np.tensordot(transform(m),F,axes=(1,i)),0,i)
                ok = certify(ms,F)
                counts[n,ok] += 1
                if not ok and len(unresolved)<15:
                    unresolved.append((ms,w))
    print("classes", k, "through n =", limit, "exact exclusions",
          sum(v for (n,ok),v in counts.items() if ok), "uncertified",
          sum(v for (n,ok),v in counts.items() if not ok), "examples", unresolved)
```
