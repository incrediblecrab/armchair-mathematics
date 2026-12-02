```python
from itertools import product
from collections import Counter
from math import isqrt

S = list(product((-1, 1), repeat=3))
E = (1, 1, 1)
axial = lambda s: s[0] == s[1] == s[2]
norm = lambda a: sum(x*x for x in a)
mod = lambda a, p: tuple(x % p for x in a)

def numerator(s, a):
    h = sum(x*y for x, y in zip(s, a))
    cross = tuple(s[(i+1)%3]*a[(i+2)%3] - s[(i+2)%3]*a[(i+1)%3]
                  for i in range(3))
    return tuple(x + 2*h*y + 4*z for x, y, z in zip(a, s, cross))

basis = [(1,0,0), (0,1,0), (0,0,1)]
normals = set()
images5 = {}
for s in S:
    cols = [numerator(s, b) for b in basis]
    assert all(sum(x*y for x,y in zip(c,d)) == 49*(i == j)
               for i,c in enumerate(cols) for j,d in enumerate(cols))
    rows = [mod(r, 7) for r in zip(*cols) if any(mod(r, 7))]
    projective = {tuple(x*pow(r[0], -1, 7) % 7 for x in r) for r in rows}
    assert len(projective) == 1
    normal = projective.pop()
    assert norm(normal) % 7 == 0
    normals.add(normal)
    image = tuple(3*x % 5 for x in numerator(s, (2,2,2)))  # 7^-1 mod 5 = 3
    images5[s] = image
    assert (image == (2,2,2)) if axial(s) else (image.count(0) == 1)
assert len(normals) == 8
print("Plane normals mod 7:", sorted(normals))
print("Images of normalized missed class mod 5:", images5)

missed5 = [a for a in product(range(1,5), repeat=3) if norm(a)%5 == 2]
assert set(missed5) == set(product((2,3), repeat=3))
eligible_counts = Counter()
derivative_counts = Counter()
for a in product(range(7), repeat=3):
    r = norm(a) % 7
    diagonal = len(set(a)) == 1
    images = {s: mod(numerator(s,a), 7) for s in S}
    eligible = [s for s in S if not any(images[s])]
    axial_images = [images[s] for s in S if axial(s)]
    assert all(norm(v)%7 == 0 for v in axial_images)
    assert all(not any(v) or len(set(v)) > 1 for v in axial_images)
    assert (not any(any(v) for v in axial_images)) == diagonal
    if not diagonal:
        derivative_counts[sum(any(v) for v in axial_images)] += 1
    if r in (3,5,6):
        assert len(eligible) == 2
        q = sum(axial(s) for s in eligible)
        assert (q == 2) == diagonal
        eligible_counts[r,q] += 1
print("Counts by (norm mod 7, number of eligible axial rotations):",
      sorted(eligible_counts.items()))
print("Off-diagonal residues by number of axial maps lowering j:",
      sorted(derivative_counts.items()))

def P(x,y,z):
    return x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2

def certificate(a):
    w, = [x//5 for x in a if x%5 == 0]
    u,v = [x if x%5 == 1 else -x for x in a if x%5]
    if u%2 == 0:
        u,v = v,u
    xyz = ((u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10)
    assert norm(a) == u*u+v*v+25*w*w == 20*P(*xyz)+2
    return (u,v,w), xyz

def nearest(start):
    seen = {start}
    layer = {start: ()}
    while layer:
        for a,path in layer.items():
            if 0 in mod(a,5):
                return len(path), a, path
        nxt = {}
        for a,path in layer.items():
            for s in S:
                b = numerator(s,a)
                if any(mod(b,7)):
                    continue
                b = tuple(x//7 for x in b)
                if b not in seen:
                    seen.add(b)
                    nxt[b] = path+(s,)
        layer = nxt
    raise AssertionError(("closed component without escape", start))

for k in range(1,65):
    q = 7**k
    a = (5*q-3,-3,-3)
    t = norm(a)
    assert t == 25*q*q-30*q+27 and t%20 == 2 and t%7 == 6
    assert (5*q)**2 <= 2*t < (5*7*q)**2
    distance,b,path = nearest(a)
    assert distance == k+1 and norm(b) == t
    uvw,xyz = certificate(b)
    if k == 4:
        print("k=4: start, t, shortest path, endpoint, f-witness, P-witness, n:",
              a,t,path,b,uvw,xyz,P(*xyz))
print("Exact BFS distances for every k=1,...,64: k+1")
print("Supplied witness independently evaluated:",
      2271**2 + 66**2 + 25*2357**2, P(227,1185,-1172))

def rf(t):
    # For t = 2 mod 5, |u| and |v| are nonzero and are 1 or 4 mod 5.
    squares = {i*i for i in range(isqrt(t)+1)}
    total = 0
    for w in range(isqrt(t)//5+1):
        m = t-25*w*w
        hits = sum(m-u*u in squares for r in (1,4)
                   for u in range(r,isqrt(m)+1,5))
        total += 4*(1+(w != 0))*hits
    return total

print("Exact ordered signed counts r_f(22), r_f(144048022):",
      rf(22), rf(144048022))
```
