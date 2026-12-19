```python
from itertools import product
from collections import Counter
from math import gcd
import numpy as np

# Edge order A0->B0->A1->B1->A0. q[e,k] is the probability
# of increment k in this orientation (the original p uses j-i).
edges = [(0,0,1), (1,0,-1), (1,1,1), (0,1,-1)]
cuts = [(tuple(3*e+k[e] for e in range(4)), l)
        for k in product(range(3), repeat=4) if sum(k)%3 == 0
        for l in range(4)]
def affine(h, rhs):
    h = np.asarray(h).reshape(4,3)
    return (*map(int,(h[:,:2]-h[:,2:]).ravel()), int(rhs-sum(h[:,2])))
expected = set()
for ix,l in cuts:
    h = np.zeros(12,dtype=int)
    h[list(ix)] = 1
    h[ix[l]] = -1
    expected.add(affine(4*h,8))

# Verify the reduced H-description against the original sign definition.
signs = np.array(list(product((-1,1), repeat=6)),dtype=int)
actual = set()
for s in signs[signs[:,0]==1]:
    for t in signs:
        h = np.array([[(-1)**(a*b)*sum(s[3*a+i]*t[3*b+(i+o*k)%3]
                       for i in range(3)) for k in range(3)] for a,b,o in edges])
        if h.max(axis=1).sum() > 6:
            actual.add(affine(h,6))
assert actual == expected
print("Nonredundant-on-product sign rows:",len(actual),flush=True)

# Exact double description, initialized by the product of four triangles.
# Homogeneous coordinates: divide each integer tuple by its first block sum.
V = {}
for k in product(range(3), repeat=4):
    x = tuple(int(j==k[e]) for e in range(4) for j in range(3))
    V[x] = sum(1<<i for i,v in enumerate(x) if not v)
for step,(ix,l) in enumerate(cuts):
    bit = 1<<(12+step)
    pos,neg = [],[]
    new = {}
    for i,(x,active) in enumerate(V.items()):
        d = 2*sum(x[:3])-sum(x[j] for j in ix)+2*x[ix[l]]
        if d >= 0:
            new[x] = active | (bit if d==0 else 0)
        if d:
            (pos if d>0 else neg).append((x,active,d,i))
    if neg and pos:
        incident = [0]*(12+step)
        for i,active in enumerate(V.values()):
            while active:
                b = active & -active
                incident[b.bit_length()-1] |= 1<<i
                active ^= b
        for x,ax,dx,i in neg:
            for y,ay,dy,j in pos:
                common = ax & ay
                if common.bit_count()<7:
                    continue
                # Adjacent iff exactly these two vertices lie on their
                # smallest common face. The polytope stays full dimensional.
                c = common
                others = ((1<<len(V))-1) ^ ((1<<i)|(1<<j))
                while c and others:
                    b = c & -c
                    others &= incident[b.bit_length()-1]
                    c ^= b
                if others:
                    continue
                z = tuple(dy*u-dx*v for u,v in zip(x,y))
                g = gcd(*z)
                z = tuple(u//g for u in z)
                new[z] = common | bit
    V = new
    if (step+1)%27==0:
        print("Cuts processed / current vertices:",step+1,len(V),flush=True)

# Quotient by edge permutations, simultaneous inversion, and translations
# whose four offsets sum to zero. All preserve the oriented polytope.
def neighbors(x):
    q = [x[j:j+3] for j in range(0,12,3)]
    for i in range(3):
        t=q.copy()
        t[i],t[i+1]=t[i+1],t[i]
        yield sum(t,())
    yield sum(((a,c,b) for a,b,c in q),())
    for i in range(1,4):
        t=q.copy()
        t[0]=q[0][-1:]+q[0][:-1]
        t[i]=q[i][1:]+q[i][:1]
        yield sum(t,())

remaining=set(V)
orbits=[]
while remaining:
    x=min(remaining)
    todo=[x]
    remaining.remove(x)
    size=0
    while todo:
        y=todo.pop()
        size+=1
        for z in neighbors(y):
            assert z in V
            if z in remaining:
                remaining.remove(z)
                todo.append(z)
    orbits.append((size,sum(x[:3]),x))
print("Vertices / orbits:",len(V),len(orbits))
print("Orbit size, denominator, oriented numerator:")
for row in orbits:
    print(*row)

N=np.array([[(-1)**((x//3)*(y//3))*(1+4*int((y-x)%3==(x//3)*(y//3)))
             for y in range(6)] for x in range(6)])
print("Seed: histogram of 42 * optimized classical score over 32 signs:",
      sorted(Counter(np.abs(signs[signs[:,0]==1]@N).sum(axis=1).tolist()).items()))
```
