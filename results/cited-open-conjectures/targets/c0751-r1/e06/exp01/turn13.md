```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd

def A(k):
    return ({(3*i-1, -1) for i in range(-k, k+2)}
            | {(2*i-1, 0) for i in range(-3*k-2, 3*k+4) if i != 1}
            | {(3*i+1, 1) for i in range(-k-1, k+1)}
            | {(-1, 2)})

# A minimum-size test of compatibility: one point over each (z,y) in A5.
B = {(-4+3*(j%4), -1, -16+3*j) for j in range(12)}
C = {(3+2*(j%5), 0, 3+2*j) for j in range(17)}
S = B | C | {(-x,-y,-z) for x,y,z in B|C} | {(-1,0,-1), (-1,2,-1)}
assert {(x,y) for x,y,z in S} == A(1)
assert {(z,y) for x,y,z in S} == A(5)
assert len(S) == len(A(5)) == 60

def primitive(v):
    g = gcd(*v)
    if not g: return None
    if next(a for a in v if a) < 0: g = -g
    return tuple(a//g for a in v)

for ax in (0,2):
    fibers = defaultdict(set)
    for p in S: fibers[p[ax],p[1]].add(p[2-ax])
    chords = defaultdict(list)
    for p,q in combinations(sorted(fibers),2):
        a,b = q[0]-p[0],q[1]-p[1]
        g = gcd(a,b)
        # Lexicographic ordering orients both chords along the same ray.
        chords[primitive((a,b))].append((p,q,g))
    twice = endpoints = coefficients = 0
    for ch in chords.values():
        if len(ch) != 2: continue
        (p,q,g),(r,s,t) = ch
        assert len({p,q,r,s}) == 4
        twice += 1
        sides = []
        for u,v,scale in ((p,q,t),(r,s,g)):
            h,k = fibers[u],fibers[v]
            lo,hi = scale*(min(k)-max(h)),scale*(max(k)-min(h))
            poly = Counter(scale*(b-a)-lo for a in h for b in k)
            assert poly[0] == poly[hi-lo] == 1
            sides.append((lo,hi,poly))
        lo,hi,P = sides[0]
        l,H,Q = sides[1]
        assert (lo,hi) == (l,H)
        endpoints += 2
        for depth in range((hi-lo)//2+1):
            for e in {depth,hi-lo-depth}:
                assert (P[e]-Q[e]) % 2 == 0
                coefficients += 1
    print("shadow",1 if ax==0 else 5,"twice directions",twice,
          "extrema matched",endpoints,"aligned coefficients compared",coefficients)

def cross(p,q):
    a,b,c = p; x,y,z = q
    return (b*z-c*y,c*x-a*z,a*y-b*x)
def levels(u):
    a,b,c = u
    return {a*x+b*y+c*z for x,y,z in S}

D = sorted({primitive(tuple(b-a for a,b in zip(p,q))) for p,q in combinations(S,2)})
line = Counter(len({cross(d,p) for p in S}) for d in D)
normals = {primitive(cross(d,e)) for d,e in combinations(D,2)}
assert None not in normals
planes = Counter(len(levels(u)) for u in normals)
u = (1,0,-1)
assert u in normals
print("generic count",len(S),"secants",len(D),"odd occupied-line counts",
      sum(v for n,v in line.items() if n%2))
print("distinct cross normals",len(normals),"odd projection counts",
      sum(v for n,v in planes.items() if n%2))
print("explicit rejecting normal",u,"m",len(levels(u)),"levels",sorted(levels(u)))
```
