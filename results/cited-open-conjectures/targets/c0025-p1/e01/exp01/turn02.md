```python
from fractions import Fraction
from itertools import combinations
from math import gcd

I = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
F = ((0,0,0,2), (0,0,2,0), (0,1,0,0), (1,0,0,0))
C = ((2,-1,0,0), (-1,2,-1,0), (0,-2,2,-1), (0,0,-1,2))
S = [tuple(tuple(I[i][j] - (C[a][i] if j == a else 0)
                 for j in range(4)) for i in range(4)) for a in range(4)]

def mul(A, B):
    return tuple(tuple(a*x+b*y+c*z+d*t for x,y,z,t in zip(*B))
                 for a,b,c,d in A)

def det(A):
    if not A:
        return 1
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**j * v * det(tuple(r[:j]+r[j+1:] for r in A[1:]))
               for j,v in enumerate(A[0]) if v)

def equations(M, k):
    return tuple(tuple(k*M[i][j]-I[i][j] for j in range(4)) for i in range(4))

def polynomial(M):
    return tuple((-1)**j * sum(det(tuple(tuple(M[u][v] for v in J) for u in J))
                               for J in combinations(range(4), j)) for j in range(5))

assert all(mul(F,s) == mul(S[3-i],F) for i,s in enumerate(S))
coset = {F}
queue = [F]
for M in queue:
    for s in S:
        N = mul(s,M)
        if N not in coset:
            coset.add(N)
            queue.append(N)
assert len(coset) == 1152

levi = {mul(a,F) for a in (I, S[0], S[3], mul(S[0],S[3]))}
remaining = coset.copy()
classes, marked = [], []
while remaining:
    M = min(remaining)
    orbit = {M}
    queue = [M]
    for N in queue:
        for s in S:
            T = mul(mul(s,N),s)
            if T not in orbit:
                orbit.add(T)
                queue.append(T)
    assert orbit <= remaining
    remaining -= orbit
    covered = bool(orbit & levi)
    if covered:
        marked.extend(orbit)
    classes.append((M,len(orbit),covered))
assert len(classes) == 11
print("Weyl classes:", len(classes), "Levi-covered twists:", len(marked), flush=True)

def add(x,y,d):
    return tuple((a+b)%d for a,b in zip(x,y))

def torus(A):
    # The columns of adj(A)/det(A) generate A^-1 Z^4 / Z^4.
    d = abs(det(A))
    points = {(0,0,0,0)}
    for j in range(4):
        rows = A[:j]+A[j+1:]
        v = tuple(((-1)**(i+j)*det(tuple(r[:i]+r[i+1:] for r in rows))) % d
                  for i in range(4))
        if v in points:
            continue
        base = points.copy()
        cur = v
        while cur not in base:
            points.update(add(x,cur,d) for x in base)
            cur = add(cur,v,d)
    assert len(points) == d
    return d, points

def fixes(A, x, d):
    a,b,c,e = x
    return all((u*a+v*b+w*c+t*e) % d == 0 for u,v,w,t in A)

for q,k in ((8,2),(32,4)):
    # Semisimple elements of SL2(q) x C_(q-1) have exponent dividing L.
    L = q*q-1
    tests = [equations(N,k) for N in marked]
    fixed = Fraction()
    rows = []
    for M,c,covered in classes:
        A = equations(M,k)
        n = abs(det(A))
        if covered:
            h = n
        else:
            d, X = torus(A)
            assert all(fixes(A,x,d) for x in X)
            e = gcd(d,L)
            stride = d//e
            Y = [tuple(a//stride for a in x) for x in X
                 if all(a % stride == 0 for a in x)]
            h = sum(any(fixes(T,y,e) for T in tests) for y in Y)
        rows.append((n,h,c,polynomial(M)))
        fixed += Fraction(c*h,1152*n)
    delta = 1-fixed
    a,b = delta.numerator, delta.denominator
    order = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    assert order % b == 0
    print("q =",q,"delta =",delta,"325A-89B =",325*a-89*b,
          "|G| =",order,"derangements =",order//b*a,flush=True)
    print("(|K_w|, hits, multiplicity, coefficients of det(I-kM) ascending)")
    for row in sorted(rows):
        print(row)
```
