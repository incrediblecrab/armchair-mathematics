```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, lcm, prod
import numpy as np
from sympy import Matrix, divisors

# Compute which rational semisimple classes meet each Lie-type subgroup.
# Work in simply connected E6 and include all three central lifts of H.
E = 2*np.eye(6, dtype=np.int16)
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    E[i,j] = E[j,i] = -1
F = np.array([[2,-1,0,0],[-1,2,-1,0],[0,-2,2,-1],[0,0,-1,2]], dtype=np.int16)
D = E[1:,1:].copy()
theta = (1,2,3,2,1,2)
assert tuple(E @ theta) == (0,0,0,0,0,1)
z = tuple(int(x) % 3 for x in 3*Matrix(E.tolist()).inv()[:,0])
neighbors = [list(map(int,np.flatnonzero(row == -1))) for row in E]

@lru_cache(None)
def alcove(m, v):
    x = [a%m for a in v]
    while True:
        for i,adj in enumerate(neighbors):
            a = 2*x[i]-sum(x[j] for j in adj)
            if a < 0:
                x[i] -= a
                break
        else:
            a = x[5]-m
            if a <= 0:
                d = gcd(m,*x)
                return (m//d,tuple(y//d for y in x))
            x = [y-a*c for y,c in zip(x,theta)]

def central_lifts(key):
    m,x = key
    return {alcove(3*m,tuple(3*a+k*m*b for a,b in zip(x,z))) for k in range(3)}

def reflections(A):
    eye = np.eye(len(A),dtype=np.int16)
    gens = []
    for i,row in enumerate(A):
        s = eye.copy()
        s[i] -= row
        gens.append(s)
    return gens

def weyl_classes(A):
    gens = reflections(A)
    eye = np.eye(len(A),dtype=np.int16)
    group = {eye.tobytes()}
    todo = [eye]
    while todo:
        a = todo.pop()
        for s in gens:
            b = s@a
            k = b.tobytes()
            if k not in group:
                group.add(k)
                todo.append(b)
    W = len(group)
    while group:
        a = np.frombuffer(group.pop(),dtype=np.int16).reshape(eye.shape)
        todo = [a]
        count = 0
        while todo:
            b = todo.pop()
            count += 1
            for s in gens:
                c = s@b@s
                k = c.tobytes()
                if k in group:
                    group.remove(k)
                    todo.append(c)
        yield Matrix(a.tolist()),Q(count,W)

def torus_points(M):
    B = M.inv()
    m = lcm(*(int(x.q) for x in B))
    gens = [tuple(int(m*x)%m for x in col) for col in B.columnspace()]
    zero = (0,)*M.rows
    seen,todo = {zero},[zero]
    while todo:
        x = todo.pop()
        for y in gens:
            b = tuple((a+c)%m for a,c in zip(x,y))
            if b not in seen:
                seen.add(b)
                todo.append(b)
    assert len(seen) == abs(M.det())
    return m,seen

def jordan_series(A, embed):
    mass = Counter()
    for w,weight in weyl_classes(A):
        m,points = torus_points(-2*w-Matrix.eye(len(A)))
        atom = weight/len(points)
        for x in points:
            mass[alcove(m,embed(x))] += atom
    assert sum(mass.values()) == 1
    return mass

ambient = jordan_series(E,lambda x:x)
assert len(ambient) == 64
print("Rational semisimple classes in simply connected ambient:", len(ambient), flush=True)
G = 2**36 * prod([4095,513,255,63,33])
for name,A,embed in [
    ("F4(2)",F,lambda x:(x[0],x[1],x[2],x[1],x[0],x[3])),
    ("Omega10-(2)",D,lambda x:(0,)+x),
]:
    hits = set().union(*(central_lifts(k) for k in jordan_series(A,embed)))
    assert hits <= ambient.keys()
    missed = ambient.keys()-hits
    lower = sum(ambient[k] for k in missed)
    print(name, "sc classes hit/missed",len(hits),len(missed),
          "certified D >=",lower*G,"delta >=",lower,
          "margin =",lower-Q(89,325),flush=True)

# For Fi22, determine the possible normalizer orders of a Sylow 11
# subgroup rather than assuming anything about elements of order 33.
gens = reflections(E)
root = np.array(theta,dtype=np.int16)
roots,todo = {tuple(root)},[root]
while todo:
    a = todo.pop()
    for s in gens:
        b = s@a
        if tuple(b) not in roots:
            roots.add(tuple(b))
            todo.append(b)
assert len(roots) == 72
eleven = next(k for k in ambient if k[0]==11)
m,x = eleven
annihilated = sum(int(np.array(r) @ E @ x)%m==0 for r in roots)
# Steinberg's unipotent count in the connected centralizer: |C|_2^2.
Csc = Q(2**annihilated,1)/ambient[eleven]
# Elements of order 11 have a unique lift of order 11.
aut = sum(alcove(m,tuple(i*y for y in x))==eleven for i in range(1,11))
N = Csc*aut/3
assert N.denominator==1 and G%121!=0
H = 2**17*3**9*5**2*7*11*13
poss = [int(n) for n in divisors(gcd(int(N),H)) if n%11==0 and (H//n)%11==1]
print("11: vanishing roots",annihilated,"|C_sc|",Csc,"automizer",aut,
      "|N_G(P)|",N,"possible |N_Fi22(P)|",poss)
assert poss
excluded = {17,19}
if all(n%3 for n in poss):
    excluded.add(33)
def projective_order(k):
    return min(u[0] for u in central_lifts(k)) if k[0]%3==0 else k[0]
# The minimum lift order need not equal the projective order for 9-elements;
# instead test divisibility of the torus coordinates modulo the actual centre.
center = central_lifts((1,(0,)*6))
def quotient_order(k):
    m,v = k
    return next(int(d) for d in divisors(m)
                if alcove(m,tuple(int(d)*a for a in v)) in center)
lower = sum(v for k,v in ambient.items() if quotient_order(k) in excluded)
print("Fi22 excluded odd parts",sorted(excluded),"certified D >=",lower*G,
      "delta >=",lower,"margin =",lower-Q(89,325))
```
