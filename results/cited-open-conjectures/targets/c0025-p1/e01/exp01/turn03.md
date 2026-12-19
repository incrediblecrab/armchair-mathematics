```python
from fractions import Fraction
from itertools import permutations
from math import gcd

I = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
F = ((0,0,0,2), (0,0,2,0), (0,1,0,0), (1,0,0,0))
C = ((2,-1,0,0), (-1,2,-1,0), (0,-2,2,-1), (0,0,-1,2))
S = [tuple(tuple(I[i][j] - (C[a][i] if j == a else 0)
                 for j in range(4)) for i in range(4)) for a in range(4)]

def mul(A,B):
    cols = tuple(zip(*B))
    return tuple(tuple(a*x+b*y+c*z+d*t for x,y,z,t in cols) for a,b,c,d in A)

def closure(seed, neighbors):
    seen, todo = {seed}, [seed]
    for x in todo:
        for y in neighbors(x):
            if y not in seen:
                seen.add(y)
                todo.append(y)
                assert len(seen) <= 1152
    return seen

coset = closure(F, lambda M: (mul(s,M) for s in S))
assert len(coset) == 1152
classes = []
while coset:
    M = min(coset)
    orbit = closure(M, lambda A: (mul(mul(s,A),s) for s in S))
    assert orbit <= coset
    coset -= orbit
    classes.append((M,len(orbit)))
assert len(classes) == 11
print("Weyl multiplicities:", sorted(c for _,c in classes), flush=True)

def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**j*v*det(tuple(r[:j]+r[j+1:] for r in A[1:]))
               for j,v in enumerate(A[0]) if v)

def kernel(A):
    n = abs(det(A))
    X = {(0,0,0,0)}
    for j in range(4):
        rows = A[:j]+A[j+1:]
        v = tuple(((-1)**(i+j)*det(tuple(r[:i]+r[i+1:] for r in rows))) % n
                  for i in range(4))
        base = tuple(X)
        for t in range(1,n+1):
            u = tuple(t*a % n for a in v)
            if u in X:
                break
            X.update(tuple((a+b)%n for a,b in zip(u,x)) for x in base)
    assert len(X) == n
    return n,X

def orbit_key(x,L):
    # Evaluate e1,...,e4 rather than the four Bourbaki simple roots.
    a,b,c,d = x
    y = (2*d+a+2*b+3*c, a+b+c, b+c, c)
    def signed_perm_key(v):
        return tuple(sorted(min(t%L,(-t)%L) for t in v))
    def reflect(v):
        h = sum(v)*((L+1)//2) % L
        return tuple(t-h for t in v)
    # The signed permutation subgroup H has index 3 in W(F4).
    # I, R, R*diag(1,1,1,-1) represent the three left H-cosets:
    # conjugating the single sign change by R reflects in a half-root.
    return min(signed_perm_key(z) for z in
               (y,reflect(y),reflect(y[:3]+(-y[3],))))

for k in (2,4,8):
    q = 2*k*k
    L = q*q-1
    # J has two twisted classes, represented by 1 and s1. These are
    # the explicit solutions of (kF-I)x=0 and (ks1F-I)x=0, scaled by L.
    U = {orbit_key(tuple((q+1)*v for v in (a,b,k*b,k*a)),L)
         for a in range(q-1) for b in range(q-1)}
    U.update(orbit_key(((q-1)*b,b,k*b,k*(q-1)*b),L) for b in range(L))

    rows = []
    for M,c in classes:
        A = tuple(tuple(k*a-i for a,i in zip(r,s)) for r,s in zip(M,I))
        n,X = kernel(A)
        stride = n//gcd(n,L)
        h = sum(orbit_key(tuple(v*L//n for v in x),L) in U for x in X
                if all(v%stride == 0 for v in x))
        rows.append((n,h,c))
    delta = sum(Fraction(c*(n-h),1152*n) for n,h,c in rows)
    a,b = delta.as_integer_ratio()
    order = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    assert order%b == 0
    print("q =",q,"(|K|, hits, multiplicity) =",sorted(rows),flush=True)
    print("delta =",delta,"325A-89B =",325*a-89*b,
          "derangements =",order//b*a,"of",order,flush=True)
```
