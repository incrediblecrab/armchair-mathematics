```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import reduce
from itertools import product
from math import gcd, prod
from pathlib import Path
import numpy as np
from sympy import Matrix

# Compute semisimple class fusion independently of CTblLib. Work on the
# coroot lattice of simply connected E6, then identify the three central lifts.
I = np.eye(6, dtype=np.int16)
A = 2*I
for i, j in [(0,1), (1,2), (2,3), (3,4), (2,5)]:
    A[i,j] = A[j,i] = -1
s = []
for i in range(6):
    v = I.copy()
    v[i] -= A[i]
    s.append(v)

def weyl_classes(gens):
    n = len(gens[0])
    def mat(k):
        return np.frombuffer(k, dtype=np.int16).reshape(n,n)
    k = np.eye(n, dtype=np.int16).tobytes()
    seen, todo = {k}, deque([k])
    while todo:
        w = mat(todo.popleft())
        for v in gens:
            k = (v @ w).tobytes()
            if k not in seen:
                seen.add(k)
                todo.append(k)
    total = len(seen)
    while seen:
        k = seen.pop()
        w0 = mat(k)
        todo.append(k)
        size = 0
        while todo:
            w = mat(todo.popleft())
            size += 1
            for v in gens:
                k = (v @ w @ v).tobytes()
                if k in seen:
                    seen.remove(k)
                    todo.append(k)
        yield w0, Fraction(size, total)

roots = set(map(tuple, I.tolist()))
todo = list(roots)
while todo:
    x = todo.pop()
    for v in s:
        y = tuple(map(int, v @ x))
        if y not in roots:
            roots.add(y)
            todo.append(y)
assert len(roots) == 72
theta = max(roots, key=sum)
a = A.tolist()
def pairings(x):
    return [sum(c*t for c,t in zip(row,x)) for row in a]

def alcove(d, x):
    x = list(x)
    while True:
        p = pairings(x)
        i = next((i for i in range(6) if p[i] < 0), None)
        if i is not None:
            x[i] -= p[i]
            continue
        excess = sum(t*y for t,y in zip(theta,p)) - d
        if excess <= 0:
            b = reduce(gcd, x, d)
            return d//b, tuple(t//b for t in x)
        x = [t-excess*y for t,y in zip(x,theta)]

def torus(M):
    m = Matrix(M.tolist())
    d = abs(int(m.det()))
    columns = (m.inv()*d).tolist()
    steps = [tuple(int(t)%d for t in col) for col in zip(*columns)]
    zero = (0,)*len(steps)
    seen, todo = {zero}, [zero]
    while todo:
        x = todo.pop()
        for v in steps:
            y = tuple((t+u)%d for t,u in zip(x,v))
            if y not in seen:
                seen.add(y)
                todo.append(y)
    assert len(seen) == d
    return d, seen

# For the twisted group use -2 on the lattice: minus the diagram
# automorphism is the longest Weyl element. The folded group is split.
def semisimple_masses(gens, sign, embed):
    mass = defaultdict(Fraction)
    for w, weight in weyl_classes(gens):
        d, elements = torus(2*w + sign*np.eye(len(w), dtype=np.int16))
        counts = Counter(alcove(d,embed(x)) for x in elements)
        for k, n in counts.items():
            mass[k] += weight*Fraction(n,d)
    assert sum(mass.values()) == 1
    return mass

def fold(x):
    u,v,w,t = x
    return u,v,w,v,u,t
cols = np.array([fold(x) for x in np.eye(4,dtype=np.int16)], dtype=np.int16).T
hs = [(v @ cols)[[0,1,2,5],:] for v in (s[0]@s[4],s[1]@s[3],s[2],s[5])]
sc = semisimple_masses(s, 1, lambda x:x)
h = semisimple_masses(hs, -1, fold)
assert len(sc) == 64 and len(h) == 16 and set(h) <= set(sc)

z = next(x for x in product(range(3),repeat=6) if any(x) and all(t%3==0 for t in pairings(x)))
def lifts(k):
    d,x = k
    return {alcove(3*d,[3*t+j*d*b for t,b in zip(x,z)]) for j in range(3)}

grouped = {}
for k in sc:
    orbit = lifts(k)
    assert orbit <= sc.keys()
    grouped[min(orbit)] = orbit

Gorder = 2**36 * prod(2**d-(-1)**d for d in (2,5,6,8,9,12)) // 3
rows = []
for (d,x), orbit in sorted(grouped.items()):
    p = pairings(x)
    order = d // reduce(gcd,p,d)
    nroots = sum(sum(t*b for t,b in zip(r,p))%d==0 for r in roots)
    mass = sum(sc[k] for k in orbit)
    # Steinberg's count: 2^nroots unipotents in the connected centralizer.
    # Any component group introduced by taking the central quotient has odd order.
    cent = Fraction(2**nroots,mass)
    assert cent.denominator == 1 and Gorder % int(cent) == 0
    hit = bool(orbit & h.keys())
    rows.append((order,int(cent),nroots,hit,mass,(d,x)))

print("Semisimple classes: sc =",len(sc),"simple quotient =",len(rows),"H =",len(h))
for hit in (False,True):
    print("Semisimple part", "meets H" if hit else "misses H",
          "(order, G-centralizer, centralizer root count):multiplicity")
    print(sorted(Counter((o,c,r) for o,c,r,b,_,_ in rows if b==hit).items()))
missing_mass = sum(m for _,_,_,hit,m,_ in rows if not hit)
prime_mass = sum(m for o,_,_,_,m,_ in rows if o%11==0 or o%19==0)
assert prime_mass == Fraction(60,209)
print("Exact mass with missing semisimple part:",missing_mass)
print("Additional certified mass beyond primes 11,19:",missing_mass-prime_mass)
print("Gap above 89/325:",missing_mass-Fraction(89,325))
print("Prime-divisible semisimple class certificates (order,centralizer,mass,alcove label):")
for o,c,r,b,m,k in rows:
    if o%11==0 or o%19==0:
        print(o,c,m,k)
print("Unipotent-fusion work still needed for a full delta: covered semisimple labels with roots")
for o,c,r,b,m,k in rows:
    if b and r:
        print(o,c,r,m,k)

# Check targeted public package locations, including compressed distribution
# archives that would not have appeared in the previous index-file check.
for root, patterns in [
    (Path.cwd(), ("ctbllib*","CTblLib*","**/ctprimar.tbl*","**/ctbllib*.tar*")),
    (Path("/var/cache/apt/archives"), ("gap-character-tables*.deb","gap-table-of-marks*.deb")),
    (Path("/usr/share"), ("gap/pkg/*[Tt][Bb][Ll]*","gap/pkg/*/[Tt][Bb][Ll]/ctprimar*")),
    (Path("/usr/local/share"), ("gap/pkg/*[Tt][Bb][Ll]*","sage/gap/pkg/*[Tt][Bb][Ll]*")),
    (Path("/opt/homebrew/opt"), ("gap*","sage*")),
]:
    for pattern in patterns:
        for path in root.glob(pattern):
            print("Local table resource:",path)
```
