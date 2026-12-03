```python
from collections import Counter, defaultdict
from itertools import combinations
from math import factorial, prod
from pathlib import Path

sources = []
for p in Path.cwd().glob("**/*"):
    if p.is_file() and not p.is_symlink() and any(
        k in p.name.lower() for k in ("varchenko", "welker", "hochst", "1805.07183")
    ):
        sources.append(str(p.relative_to(Path.cwd())))
print("Local primary-source candidates:", sorted(sources))

# Resolve XYZ in the Pappus configuration, then add a negatively parallel copy a of A.
names = "ABCDEFXYZa"
n = len(names)
E = (1 << n) - 1
def cross(u, v):
    return tuple(u[(i+1)%3]*v[(i+2)%3] - u[(i+2)%3]*v[(i+1)%3] for i in range(3))
def meet(i, j, k, l):
    w = cross(cross(points[i], points[j]), cross(points[k], points[l]))
    assert w[2]
    return tuple(v if w[2] > 0 else -v for v in w)
def sign(x):
    return (x > 0) - (x < 0)

points = [(x,y,1) for x,y in [(0,0),(1,0),(3,0),(0,1),(2,1),(7,1)]]
points += [meet(0,4,1,3), meet(0,5,2,3), meet(1,5,2,4)]
raw = {s: sign(sum(a*b for a,b in zip(cross(points[s[0]],points[s[1]]),points[s[2]])))
       for s in combinations(range(9),3)}
assert raw[6,7,8] == 0
raw[6,7,8] = 1

from functools import lru_cache
@lru_cache(None)
def chi(i,j,k):
    s = (i,j,k)
    u = tuple(0 if x == 9 else x for x in s)
    if len(set(u)) < 3:
        return 0
    return (-1)**(s.count(9) + sum(u[a]>u[b] for a,b in combinations(range(3),2))) * raw[tuple(sorted(u))]
bases = [s for s in combinations(range(n),3) if chi(*s)]
for b in bases:
    for h in range(3):
        i,j,k = b[h:] + b[:h]
        for c in bases:
            assert any(chi(c[v],j,k)*chi(*(c[:v]+(i,)+c[v+1:])) == chi(i,j,k)*chi(*c)
                       for v in range(3))
bm = [sum(1<<i for i in b) for b in bases]
rk = [max((s&b).bit_count() for b in bm) for s in range(E+1)]
flats = [s for s in range(E+1) if all(rk[s|1<<i]>rk[s] for i in range(n) if not s>>i&1)]
def sub(s):
    v = s
    while True:
        yield v
        if not v: break
        v = (v-1)&s
def beta(s):
    return (-1)**(rk[s]-1)*sum((-1)**v.bit_count()*(rk[s]-rk[v]) for v in sub(s)) if s else 0
def tminor(k,j):
    # (-1)^rank chi(-1) for (P|k)/j, independently of the face enumeration.
    return sum((-1)**(v.bit_count()+rk[j|v]-rk[j]) for v in sub(k^j))
def label(s):
    return "".join(names[i] for i in range(n) if s>>i&1)

C = {tuple(h*chi(i,j,k) for k in range(n))
     for i,j in combinations(range(n),2) for h in (1,-1)}
zero = (0,)*n
C.discard(zero)
faces, todo = {zero}, [zero]
while todo:
    u = todo.pop()
    for v in C:
        w = tuple(a or b for a,b in zip(u,v))
        if w not in faces:
            faces.add(w)
            todo.append(w)
def z(u):
    return sum(1<<i for i,v in enumerate(u) if not v)
Z = {u:z(u) for u in faces}
topes = sorted(u for u in faces if not Z[u])
assert Counter(Z.values()) == Counter({j:tminor(E,j) for j in flats})
counts = Counter()
for p in topes:
    below = [u for u in faces if all(a in (0,b) for a,b in zip(u,p))]
    for e in range(n):
        ez = [u for u in below if not u[e]]
        d = min(ez, key=lambda u: Z[u].bit_count())
        assert all(all(a in (0,b) for a,b in zip(u,d)) for u in ez)
        counts[e,d] += 1
checks = 0
for d,j in Z.items():
    for e in range(n):
        if j>>e&1:
            assert counts[e,d] == 2*beta(j)
            checks += 1

# Recover the proposed local coefficient by the pointed degree recursion,
# independently for every possible pointed element of each restriction.
c = {}
for k in sorted(set(flats)-{0}, key=int.bit_count):
    ck = {tminor(k,0)//2 - sum(tminor(k,j)*cj for j,cj in c.items()
                               if j&k == j and j>>e&1)
          for e in range(n) if k>>e&1}
    assert ck == {beta(k)}
    c[k] = ck.pop()

# Independently extract the actual central determinant orders, not from face counts.
# With topes ordered (p,-p) and b_e=x, det V = f(x)f(-x), f(x)=det(A+xB).
primes = [2,3,5,7,11,13,17,19,23,29]
weights = [prod(primes[i] for i in range(n) if s>>i&1) for s in range(E+1)]
def det(a):
    a = [r[:] for r in a]
    sg, prev = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            j = next((j for j in range(k+1,len(a)) if a[j][k]), None)
            if j is None: return 0
            a[k],a[j] = a[j],a[k]
            sg = -sg
        row = a[k]
        for i in range(k+1,len(a)):
            u, v = a[i], a[i][k]
            for j in range(k+1,len(a)):
                u[j] = (u[j]*row[k]-v*row[j])//prev
        prev = row[k]
    return sg*a[-1][-1]
def interpolate(values):
    out, falling = [0]*len(values), [1]
    for k in range(len(values)):
        a, rem = divmod(values[0],factorial(k))
        assert not rem
        for i,v in enumerate(falling):
            out[i] += a*v
        falling = [b-k*a for a,b in zip(falling+[0],[0]+falling)]
        values = [b-a for a,b in zip(values,values[1:])]
    while out[-1] == 0: out.pop()
    return out
def strip(f,u):
    order = 0
    while len(f)>1:
        q = [f[0]]
        for a in f[1:-1]:
            q.append(a+u*q[-1])
        if f[-1]+u*q[-1]: break
        f,order = q,order+1
    return f,order

orders = {}
degrees = []
for e in range(n):
    bit = 1<<e
    pos = [sum(1<<i for i,v in enumerate(p) if v>0) for p in topes if p[e]>0]
    A = [[weights[p^q] for q in pos] for p in pos]
    B = [[weights[(E^bit)^(p^q)] for q in pos] for p in pos]
    f = interpolate([det([[a+x*b for a,b in zip(ra,rb)] for ra,rb in zip(A,B)])
                     for x in range(len(pos)+1)])
    degrees.append(2*(len(f)-1))
    for j in flats:
        if j&bit:
            u = weights[j^bit]
            f,plus = strip(f,u)
            f,minus = strip(f,-u)
            m = plus+minus
            assert m == orders.setdefault(j,m) == tminor(E,j)*c[j]
    assert len(f) == 1
    assert f[0]**2 == prod((1-weights[j]**2)**(tminor(E,j)*c[j])
                            for j in c if not j&bit)

print("Rank, bases, covectors, topes, nonempty flats:", rk[E],len(bases),len(faces),len(topes),len(c))
print("Pointed face multiplicities checked individually:", checks)
print("Actual determinant degrees by element:", dict(zip(names,degrees)))
print("All nonzero flat orders extracted from determinant slices:",
      {label(j):m for j,m in orders.items() if m})
print("For e=A, (flat, #faces, recovered local c, actual order):",
      [(label(j),tminor(E,j),c[j],orders[j]) for j in flats if j&1 and orders[j]])
```
