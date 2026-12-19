```python
from pathlib import Path
from itertools import combinations
from functools import cache
from collections import Counter
from math import prod
import sympy as sp

root = Path.cwd()
docs = []
if root not in (Path("/"), Path("/tmp"), Path.home()):
    for p in root.glob("**/*"):
        if not p.is_file() or p.suffix.lower() not in {".pdf", ".tex", ".bib", ".txt"}:
            continue
        if any(s in p.name.lower() for s in ("varchenko", "welker", "hochst")):
            docs.append(str(p.relative_to(root)))
        elif p.suffix.lower() in {".tex", ".bib", ".txt"} and p.stat().st_size < 5_000_000:
            text = p.read_bytes().lower()
            if b"welker" in text and b"varchenko" in text:
                docs.append(str(p.relative_to(root)))
print("Task-local primary-source or citation candidates:", docs)

# A proper flat with beta > 1, an antiparallel pair in its restriction,
# and three parallel elements in its contraction. The same factor
# survives deconing at g, so its multiplicity can be measured twice.
A = ((1,0,0),(-1,0,0),(0,1,0),(1,1,0),(1,-1,0),
     (0,0,1),(1,0,1),(0,1,1))
n = len(A)
g = 5
E = (1 << n)-1
J = (1 << 5)-1
def ids(m):
    return [i for i in range(n) if m >> i & 1]
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def sign(x):
    return (x>0)-(x<0)
@cache
def rank(m):
    v = [A[i] for i in ids(m)]
    for a,b in combinations(v,2):
        c = cross(a,b)
        if any(c):
            return 3 if any(dot(c,d) for d in v) else 2
    return int(bool(v))
def sub(m):
    u = m
    while True:
        yield u
        if not u: break
        u = (u-1)&m

zero = (0,)*n
rays = set()
for a,b in combinations(A,2):
    c = cross(a,b)
    if any(c):
        d = tuple(sign(dot(c,v)) for v in A)
        rays.update((d, tuple(-s for s in d)))
cov, todo = {zero}, [zero]
while todo:
    d = todo.pop()
    for c in rays:
        if all(x*y>=0 for x,y in zip(d,c)):
            h = tuple(x or y for x,y in zip(d,c))
            if h not in cov:
                cov.add(h)
                todo.append(h)
T = sorted(t for t in cov if 0 not in t)
flats = sorted({sum((x==0)<<i for i,x in enumerate(d)) for d in cov}-{0})
m = {}
for F in flats:
    s = rank(F)
    beta = (-1)**(s-1)*sum((-1)**u.bit_count()*(s-rank(u)) for u in sub(F))
    nt = (-1)**(3-s)*sum((-1)**(u.bit_count()+3-rank(F|u)) for u in sub(E^F))
    m[F] = beta*nt

counts = Counter()
for t in T:
    below = [d for d in cov if all(not x or x==y for x,y in zip(d,t))]
    for e in range(n):
        faces = [d for d in below if not d[e]]
        dmax = tuple(t[i] if any(d[i] for d in faces) else 0 for i in range(n))
        assert dmax in faces
        counts[dmax,e,t[e]] += 1
for d in sorted(cov):
    F = sum((x==0)<<i for i,x in enumerate(d))
    if F in (E,J):
        pairs = [(counts[d,e,1], counts[d,e,-1]) for e in ids(F)]
        print("D =",d,"(+,-) counts in zero-coordinate order:",pairs)
        if F == J:
            print("  topes for e=0:",
                  [t for t in T if all(not x or x==y for x,y in zip(d,t))
                   and not any(h!=d and not h[0]
                               and all(not x or x==y for x,y in zip(d,h))
                               and all(not x or x==y for x,y in zip(h,t)) for h in cov)])

# Leave b0 = X indeterminate, other weights distinct primes. Verify the
# full polynomial in X by a degree bound on both sides, not by sampling.
base = [0,2,3,5,7,11,13,17]
for affine in (False,True):
    w = base.copy()
    if affine: w[g]=0
    S = [t for t in T if not affine or t[g]>0]
    active = {F:k//(2 if affine else 1) for F,k in m.items()
              if k and (not affine or not (F>>g & 1))}
    if affine: assert all(m[F]%2==0 for F in active)
    sep = [[sum((x!=y)<<i for i,(x,y) in enumerate(zip(t,u))) for u in S] for t in S]
    degree = max(len(S), sum(2*k for F,k in active.items() if F&1))
    for X in range(degree+1):
        w[0] = X
        mon = [prod(w[i] for i in ids(F)) for F in range(1<<n)]
        det = int(sp.Matrix([[mon[f] for f in row] for row in sep]).to_DM().det())
        assert det == prod((1-mon[F]**2)**k for F,k in active.items())
    factors = sorted((prod(base[i] for i in ids(F^1)),k)
                     for F,k in active.items() if F&1)
    print("affine" if affine else "central", "size",len(S),
          "interpolation nodes",degree+1,
          "X-dependent factors (c,k) for (1-c^2 X^2)^k:",factors)
    assert [k for c,k in factors if c==210] == [2 if affine else 4]
```
