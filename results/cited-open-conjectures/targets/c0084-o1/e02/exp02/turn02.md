```python
from dataclasses import dataclass
from itertools import permutations
from collections import Counter

# Exact arithmetic on c+d*k for all integers k>=0. A comparison that
# could change truth value anywhere on the ray is an error.
@dataclass(frozen=True)
class L:
    c: int
    d: int = 0

    def __add__(a, b):
        b = lin(b)
        return L(a.c+b.c, a.d+b.d)
    __radd__ = __add__

    def __neg__(a):
        return L(-a.c, -a.d)
    def __sub__(a, b):
        return a + (-lin(b))
    def __rsub__(a, b):
        return lin(b) + (-a)
    def __mul__(a, b):
        return L(a.c*b, a.d*b)
    __rmul__ = __mul__

    def sign(a):
        if a.d:
            assert a.c*a.d > 0, ("nonuniform sign", a)
        return (a.c > 0) - (a.c < 0)
    def __abs__(a):
        return a * a.sign()
    def floor_div(a, b):
        assert a.d % b == 0
        return L(a.c//b, a.d//b)

def lin(a):
    return a if isinstance(a,L) else L(a)

def keys(p):
    a,b,c = p
    return (a,b,c,b-c,c-a,a-b)

def linked(p,r):
    if p == r:
        return False
    return any((i-j).sign() == 0 for i,j in zip(keys(p),keys(r)))

def length(p):
    a,b,c = p
    return sum(abs(v)-(v.sign()>0) for v in (a-b,a-c,b-c,a,b,-c))

def sphere_counts(n,p):
    def lower(a,b):
        return a if (a-b).sign() <= 0 else b
    bounds = [lower(3*n,6*n-3*abs(v)) for v in p]
    bounds += [(6*n-abs(v)).floor_div(3) for v in keys(p)[3:]]
    counts = []
    for i,h in enumerate(bounds):
        v = h-p[i%3]
        assert v.d % 2 == 0
        counts.append(h-v.c%2)
    return sum(counts[:3]),sum(counts[3:])

def orbit(p):
    return {tuple(s*v for v in r) for r in permutations(p) for s in (1,-1)}

def check(n):
    w,o,x = (-2*n,n,n),(-n,-n,2*n),(-n,2*n-1,1-n)
    mu = (n+1,n-2,1-2*n)
    nu = (n,n-1,1-2*n)
    z = (1-2*n,n-1,n)
    # E=max(p)-min(p), D=max |p_i| cannot decrease going upward.
    # From x to w their respective ranges are [3n-1,3n], [2n-1,2n].
    # A dominant triple is (E-D,2D-E,-D); E=3n-1,D=2n is not dominant.
    pts = orbit(w) | orbit(mu) | orbit(nu)
    assert len(pts) == 30
    for p0,expected in [(w,(6*n,4*n)),(mu,(6*n,4*n)),(nu,(6*n+2,4*n-2))]:
        for p in orbit(p0):
            assert sphere_counts(n,p) == expected
    pts.remove(o)
    lens = {p:length(p) for p in pts}
    assert (length(o),lens[w],lens[x]) == (10*n,10*n-1,10*n-7)
    edges = {p:{r for r in pts if linked(p,r) and (lens[r]-lens[p]).sign()>0} for p in pts}
    # Restrict to vertices actually below w as well as above x.
    lo,hi = {w},{x}
    while True:
        a = lo | {p for p in pts if edges[p] & lo}
        b = hi | {r for p in hi for r in edges[p]}
        if (a,b) == (lo,hi):
            break
        lo,hi = a,b
    interval = lo & hi
    star = edges[x] & lo
    q = {p:sum(sphere_counts(n,p))-int(linked(p,o))-lens[w] for p in interval}
    assert all(v.d == 0 for v in q.values())
    pos = [(n-1,1-2*n,n),(1-2*n,n,n-1),(-n-1,2*n-1,2-n),(2-n,2*n-1,-n-1)]
    zero = [(-n,1-n,2*n-1),(-n,2*n,-n)]
    assert star == set(pos + zero)
    assert q[x] == L(0) and all(q[p]==L(1) for p in pos) and all(q[p]==L(0) for p in zero)
    assert z in edges[pos[0]] and z not in star and q[z]==L(1)
    hist = Counter()
    for p in interval:
        h = lens[p]-lens[x]
        assert h.d == 0
        hist[h.c,q[p].c] += 1
    return (tuple(sorted(hist.items())),
            tuple((lens[p]-lens[x]).c for p in pos+zero+[z]))

# On each unbounded congruence class, slopes stay integral after /3
# and parity rounding. Small parameters are evaluated individually.
results = {check(L(n)) for n in range(4,16)}
results.update(check(L(16+r,6)) for r in range(6))
assert len(results)==1
hist,increments = results.pop()
print("All n>=4: upper quotient histogram (rank above x, defect):", hist)
print("Rank increments, four positive neighbors then two zero then hidden z:", increments)
print("Direction-class spherical counts verified on every point of all three orbits.")
```
