```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from math import gcd, lcm, comb
import numpy as np

def prim(v):
    v = tuple(v)
    g = gcd(*v)
    if not g:
        return v
    if next(t for t in v if t) < 0:
        g = -g
    return tuple(t // g for t in v)

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

I = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
ij = tuple(combinations(range(4), 2))
P = list(I)
for i, j in ij:
    for s in (1, -1):
        P.append(tuple(I[i][k] + s*I[j][k] for k in range(4)))
P += [(1,) + s for s in product((1, -1), repeat=3)]
assert len(set(P)) == 24

def wedge(a, b):
    return prim(a[i]*b[j] - a[j]*b[i] for i, j in ij)

def det3(a, b, c, i, j, k):
    return (a[i]*(b[j]*c[k]-b[k]*c[j]) -
            a[j]*(b[i]*c[k]-b[k]*c[i]) +
            a[k]*(b[i]*c[j]-b[j]*c[i]))

def plane(a, b, c):
    return prim((det3(a,b,c,1,2,3), -det3(a,b,c,0,2,3),
                 det3(a,b,c,0,1,3), -det3(a,b,c,0,1,2)))

def equations(a, b):
    out = []
    for e in I:
        h = plane(a, b, e)
        if any(h) and h not in out:
            out.append(h)
            if len(out) == 2:
                return tuple(out)
    raise AssertionError("dependent line generators")

# All projective secants and all intersections of distinct secants.
lines = {}
for a, b in combinations(P, 2):
    lines.setdefault(wedge(a,b), (a,b))
L = list(lines.values())
eq = [equations(a,b) for a,b in L]
X = P.copy()
index = {x:i for i,x in enumerate(X)}
on = [{i for i,p in enumerate(P) if dot(u,p) == dot(v,p) == 0}
      for u,v in eq]
sitebits = [sum(1 << i for i in s) for s in on]
for i, (a,b) in enumerate(L):
    for j in range(i):
        u,v = eq[j]
        s,t = dot(u,a), dot(u,b)
        if s == t == 0:
            u,v = v,u
            s,t = dot(u,a), dot(u,b)
        assert s or t
        x = prim(s*q - t*p for p,q in zip(a,b))
        if dot(v,x):
            continue
        k = index.get(x)
        if k is None:
            k = index[x] = len(X)
            X.append(x)
        on[i].add(k)
        on[j].add(k)
linepoints = [sum(1 << k for k in s) for s in on]
pointlines = [0]*len(X)
for i,s in enumerate(on):
    for k in s:
        pointlines[k] |= 1 << i

rootplanes = {plane(a,b,c) for a,b,c in combinations(P,3)}
rootplanes.discard((0,0,0,0))
maxcoplanar = max(sum(dot(h,p) == 0 for p in P) for h in rootplanes)
print("secants by site occupancy:", sorted(Counter(m.bit_count() for m in sitebits).items()),
      "intersection sites including roots:", len(X), "max coplanar roots:", maxcoplanar,
      flush=True)

# Every permutation used for reduction comes from an invertible linear map.
def had(p):
    return tuple(sum((-1)**((i&j).bit_count()) * p[j] for j in range(4))
                 for i in range(4))
def block(p):
    a,b,c,d = p
    return (a+b,a-b,c+d,c-d)
maps = [lambda p:p[1:]+p[:1], lambda p:(p[1],p[0],p[2],p[3]),
        lambda p:(-p[0],)+p[1:], had, block]
gens = [tuple(P.index(prim(f(p))) for p in P) for f in maps]
assert all(len(set(g)) == 24 for g in gens)
identity = tuple(range(24))
group = [identity]
known = {identity}
for a in group:
    for g in gens:
        b = tuple(g[i] for i in a)
        if b not in known:
            known.add(b)
            group.append(b)
images = np.asarray([[1 << i for i in a] for a in group], dtype=np.uint32).T
tab = np.zeros((3,256,len(group)), dtype=np.uint32)
for k in range(3):
    for b in range(1,256):
        low = b & -b
        tab[k,b] = tab[k,b ^ low] | images[8*k+low.bit_length()-1]
seen = bytearray(1 << 24)
seen_np = np.frombuffer(seen, dtype=np.uint8)
reps = []
m = (1 << 12)-1
while m < 1 << 24:
    if not seen[m]:
        orbit = np.unique(tab[0,m&255] | tab[1,(m>>8)&255] | tab[2,m>>16])
        assert not seen_np[orbit].any()
        seen_np[orbit] = 1
        reps.append((m,len(orbit)))
    b = m & -m
    t = m+b
    m = t | (((t^m)//b) >> 2)
assert sum(w for _,w in reps) == comb(24,12)
print("group size, orbit count, total masks:", len(group), len(reps),
      sum(w for _,w in reps), flush=True)

# A flat's membership mask includes every possible partner intersection
# and every root, with the original 24 root bits in their original positions.
XA = np.asarray(X, dtype=np.int64)
bound = max(abs(y) for x in X for y in x)
@lru_cache(maxsize=131072)
def plane_members(h):
    assert bound*sum(map(abs,h)) < 2**63
    zero = XA @ np.asarray(h, dtype=np.int64) == 0
    return int.from_bytes(np.packbits(zero, bitorder="little").tobytes(), "little")

@lru_cache(maxsize=65536)
def line_members(i,j):
    u,v = equations(X[i],X[j])
    return plane_members(u) & plane_members(v)

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def affine(m,h):
    pts = [P[i] for i in bits(m)]
    den = [dot(p,h) for p in pts]
    assert all(den)
    scale = lcm(*map(abs,den))
    omit = next(i for i,t in enumerate(h) if t)
    return [tuple((scale//q)*p[i] for i in range(4) if i != omit)
            for p,q in zip(pts,den)]

def certificate(A):
    D = sorted({prim(y-x for x,y in zip(p,q)) for p,q in combinations(A,2)})
    ns = {d:len({cross(p,d) for p in A}) for d in D}
    U = {prim(cross(d,e)) for d,e in combinations(D,2)}
    ms = {u:len({dot(u,p) for p in A}) for u in U}
    return ns,ms

def odd_witness(A,ns,ms):
    for d,n in ns.items():
        if n%2:
            a = next(v for e in ((1,0,0),(0,1,0),(0,0,1)) if any(v:=cross(d,e)))
            b = cross(d,a)
            for t in range(len(ns)+1):
                u = prim(x+t*y for x,y in zip(a,b))
                levels = sorted({dot(p,u) for p in A})
                if len(levels) == n:
                    return u,levels
            raise AssertionError("failed generic normal construction")
    return next(((u,sorted({dot(u,p) for p in A})) for u,n in ms.items() if n%2), None)

class_reps = Counter()
class_masks = Counter()
attempt = Counter()
valid = Counter()
family = []
fixed = []
winner = []
def search(m,weight):
    E = [i for i,v in enumerate(sitebits) if (r:=(m&v).bit_count()) >= 2 and r%2 == 0]
    if len(E)%2:
        return "odd total number of even-occupancy lines"
    eb = sum(1 << i for i in E)
    good = 0
    for k,v in enumerate(pointlines):
        if not (m & (1 << k)):
            s = (eb & v).bit_count()
            if s >= 2 and s%2 == 0:
                good |= 1 << k
    opts = sorted((linepoints[i] & good for i in E), key=int.bit_count)
    if opts and not opts[0]:
        return "an even-occupancy line has no parity-compatible intersection"
    found = False
    def visit(basis,closed,h=None):
        nonlocal found
        r = len(basis)
        attempt[r] += 1
        if closed & m:
            return
        valid[r] += 1
        need = next((o for o in opts if not (o & closed)), None)
        if need is None:
            found = True
            if r < 3:
                family.append((m,weight,tuple(X[k] for k in basis)))
            else:
                A = affine(m,h)
                ns,ms = certificate(A)
                assert all(n%2 == 0 for n in ns.values())
                fixed.append((m,weight,h,dict(Counter(ms.values()))))
                if all(n%2 == 0 for n in ms.values()):
                    winner.append((m,h,A,dict(Counter(ns.values())),dict(Counter(ms.values()))))
            return
        if r == 3:
            return
        for k in bits(need):
            if r == 0:
                visit((k,),1 << k)
            elif r == 1:
                i = basis[0]
                visit((i,k),line_members(min(i,k),max(i,k)))
            else:
                i,j = basis
                h = plane(X[i],X[j],X[k])
                assert any(h)
                visit((i,j,k),plane_members(h),h)
    visit((),0)
    return "line-even charts exist" if found else "incompatible infinity-plane constraints"

for m,w in reps:
    label = search(m,w)
    class_reps[label] += 1
    class_masks[label] += w
print("outcomes (representatives, labeled masks):",
      {s:(class_reps[s],class_masks[s]) for s in class_reps})
print("branch nodes by vector rank: attempted", sorted(attempt.items()),
      "avoiding selected sites", sorted(valid.items()))
print("line-even fixed charts:", len(fixed), fixed[:20])
print("line-even positive-dimensional families:", len(family), family[:30])
print("fixed all-even certificates (generic count 12):", winner[:5])

m,h = (1 << 12)-1,(1,2,3,5)
A = affine(m,h)
ns,ms = certificate(A)
print("audit mask, h, affine coordinates:", hex(m),h,A)
print("audit n and exceptional m histograms:", sorted(Counter(ns.values()).items()),
      sorted(Counter(ms.values()).items()))
print("audit odd normal and distinct dot products:", odd_witness(A,ns,ms))
```
