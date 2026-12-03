```python
from fractions import Fraction
from math import gcd, lcm, prod
import sympy as sp

I = sp.eye(6)
A = 2*I
for i, j in [(1,3), (3,4), (4,5), (5,6), (2,4)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
alpha = [tuple(map(int, A[:,i])) for i in range(6)]
S = [I - A[:,i]*I[i,:] for i in range(6)]

def reflect(x, i):
    return tuple(a - x[i]*b for a,b in zip(x, alpha[i]))

def orbit(x):
    seen, todo = {x}, [x]
    for v in todo:
        for i in range(6):
            u = reflect(v, i)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return sorted(seen)

weights = orbit((1,0,0,0,0,0))
roots = [r for r in orbit(alpha[0]) if next(x for x in r if x) > 0]
assert (len(weights), len(roots)) == (27,36)
index = {v:i for i,v in enumerate(weights)}
edges = []
for r in roots:
    pairs = []
    for i,v in enumerate(weights):
        u = tuple(a+b for a,b in zip(v,r))
        if u in index:
            pairs.append((i,index[u]))
    assert len(pairs) == 6
    edges.append(pairs)

gens = [bytes(index[reflect(v,i)] for v in weights) for i in range(6)]
pad = bytes(256-27)
tables = [s+pad for s in gens]
identity = bytes(range(27))
words, elements = {identity:b""}, [identity]
for p in elements:
    for i,tab in enumerate(tables):
        h = p.translate(tab)
        if h not in words:
            words[h] = bytes([i])+words[p]
            elements.append(h)
assert len(elements) == 51840

seen, classes = set(), []
for p in elements:
    if p in seen:
        continue
    seen.add(p)
    cls = [p]
    for h in cls:
        tab = h+pad
        for s,stab in zip(gens,tables):
            k = s.translate(tab).translate(stab)
            if k not in seen:
                seen.add(k)
                cls.append(k)
    classes.append((p,51840//len(cls)))
assert len(classes) == 25 and sum(Fraction(1,c) for _,c in classes) == 1

def deranges(p, mask):
    parent = list(range(27))
    def find(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for j,pairs in enumerate(edges):
        if mask & (1<<j):
            for a,b in pairs:
                parent[find(a)] = find(b)
    return all(find(i) != find(p[i]) for i in range(27))

def order(p):
    visited, n = set(), 1
    for i in range(27):
        j, k = i, 0
        while j not in visited:
            visited.add(j)
            j, k = p[j], k+1
        if k:
            n = lcm(n,k)
    return n

q = 2
delta, weyl = Fraction(0), Fraction(0)
print("simple-reflection word | order(w) | C_W | fixed weights | torus order | N_w | contribution")
for p,c in classes:
    w = I
    for i in words[p]:
        w = w*S[i]
    assert all(tuple(w*sp.Matrix(v)) == weights[p[i]] for i,v in enumerate(weights))
    B = q*I-w
    d = abs(int(B.det()))
    # Rows of B^{-1} generate Hom(X/BX,Q/Z); use common denominator d.
    H = d*B.inv()
    steps = [tuple(map(int,H[i,:])) for i in range(6)]
    zero = (0,)*6
    visited, points = {zero}, [zero]
    for v in points:
        for h in steps:
            u = tuple((a+b)%d for a,b in zip(v,h))
            if u not in visited:
                visited.add(u)
                points.append(u)
    assert len(points) == d
    cache, N = {}, 0
    for t in points:
        mask = sum(1<<j for j,r in enumerate(roots)
                   if sum(a*b for a,b in zip(t,r)) % d == 0)
        if mask not in cache:
            cache[mask] = deranges(p,mask)
        N += cache[mask]
    fixed = sum(i == j for i,j in enumerate(p))
    mass = Fraction(N,c*d)
    delta += mass
    if not fixed:
        weyl += Fraction(1,c)
    print("".join(str(i+1) for i in words[p]) or "id",
          order(p), c, fixed, d, N, mass)
    if order(p) == 9:
        assert mass == Fraction(8,73)

size = q**36 * prod(q**i-1 for i in (2,5,6,8,9,12)) // gcd(3,q-1)
degree = (q**9-1)*(q**12-1)//((q-1)*(q**4-1))
D = size*delta
assert D.denominator == 1 and weyl == Fraction(371,810)
print("degree, simple order, D, delta, 325D-89|G|:")
print(degree, size, D, delta, 325*D-89*size)
```
