```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import sympy as sp

X = (0,9,18,32,41)
C = [(0,)+s for s in product(range(3), repeat=4)]
M = [tuple(s.count(i) for i in range(5))
     for s in combinations_with_replacement(range(5), 3)]
mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
wp = (1,2,3)
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))

w = sp.Symbol("w")
x = sp.symbols("x0:5")
cubics = []
for t in range(7):
    U = [u for u in M if dot(range(5),u)%7 == t]
    R = [[wp[dot(C[n],u)%3] for u in U] for n in X]
    piv = []
    for j in range(len(U)):
        k = len(piv)
        l = next((l for l in range(k,5) if R[l][j]),None)
        if l is None:
            continue
        R[k],R[l] = R[l],R[k]
        inv = (0,1,3,2)[R[k][j]]
        R[k] = [mul[inv][a] for a in R[k]]
        for l in range(5):
            if l!=k:
                c = R[l][j]
                R[l] = [a^mul[c][b] for a,b in zip(R[l],R[k])]
        piv.append(j)
    for j in set(range(len(U)))-set(piv):
        terms = [(U[j],1)]+[(U[v],R[i][j]) for i,v in enumerate(piv) if R[i][j]]
        cubics.append(sum((0,1,w,w+1)[a]*sp.prod(b**e for b,e in zip(x,u))
                          for u,a in terms))

F = [f.subs(x[0],1) for f in cubics]+[w**2+w+1]
V = x[1:]+(w,)
G = sp.groebner(F,*V,modulus=2,order="grevlex")
print("Exceptional case: affine GB, order grevlex, variables",V)
for p in G.polys:
    print(" ",p.LM(order=G.order).exponents,":",p.as_expr())
print("Coordinate-boundary components on chart x0=1:")
for y in x[1:]:
    B = sp.groebner([f.subs(y,0) for f in F],*(v for v in V if v!=y),
                     modulus=2,order="grevlex")
    if B.polys and B.polys[0].as_expr()!=1 and not B.is_zero_dimensional:
        print(" ",y,"= 0:",[p.as_expr() for p in B.polys])
        
# Look also for a line obstruction not visible from coordinate restrictions.
def times(a,b):
    c = 0
    while b:
        if b&1: c ^= a
        a <<= 1
        if a&64: a ^= 0b1000011
        b >>= 1
    return c
pw = [1]
for i in range(63):
    pw.append(times(pw[-1],2))
assert len(set(pw[:63]))==63 and pw[63]==1
P = [tuple(pw[(21*c+9*k*i)%63] for i,c in enumerate(C[n][1:],1))
     for n in X for k in range(7)]
lines = Counter()
for a,b in combinations(P,2):
    v = [s^t for s,t in zip(a,b)]
    j = next(i for i,s in enumerate(v) if s)
    inv = pw[63-pw.index(v[j])]
    u = tuple(times(s,inv) for s in v)
    p = tuple(s^times(a[j],t) for s,t in zip(a,u))
    lines[p,u] += 1
print("Secant lines by number of incident unordered pairs:", sorted(Counter(lines.values()).items()))
if max(lines.values()) >= 6:
    line = max(lines,key=lines.get)
    print("Explicit line (point,direction), primitive element 2 mod z^6+z+1:",line)
```
