```python
from fractions import Fraction as F
from itertools import permutations, combinations_with_replacement
from functools import cache
from math import gcd
import sympy as s

# Audit the two spectral majorants before verifying the cone covering.
I, J = s.eye(5), s.ones(5)
A = s.Matrix(5, 5, lambda i,j: int((i-j) % 5 in (1,4)))
C = J-A
alpha = (s.sqrt(5)-1)/2
K = (2*alpha*I + alpha**2*A - (J-I-A))/5
assert (K*K-alpha*K).applyfunc(s.simplify) == s.zeros(5)
assert (C*K+alpha*K).applyfunc(s.simplify) == s.zeros(5)
assert s.simplify(K.trace()-2*alpha) == 0
print("unweighted complement-with-loops charpoly:", s.factor(C.charpoly().as_expr()))
slacks = [s.simplify(s.Rational(1,16)-K[0,0]**2),
          s.simplify(s.Rational(1,80)-2*K[0,1]**2),
          s.simplify(s.Rational(2,25)-2*K[0,2]**2)]
assert all(z.is_nonnegative for z in slacks)
print("exact coefficient slacks for first majorant:", slacks)

V = s.Matrix([[1,0],[0,1],[1,0],[s.Rational(1,2),s.Rational(1,2)],[0,1]])
Z = s.diag(1,1,-1,1,-1)
T = Z*(C-V*V.T-s.diag(0,0,0,s.Rational(1,2),0))*Z
assert T == s.Matrix([[0,0,0,F(1,2),0],[0,0,0,F(1,2),0],
                      [0,0,0,F(1,2),1],[F(1,2),F(1,2),F(1,2),0,F(1,2)],
                      [0,0,1,F(1,2),0]])
print("second majorant: residual is a positive star of weight 1/2 plus edge (2,4) of weight 1")

r,b,N,e = s.symbols("r b N e")
c = (r+1)/(r+2)
n = r*b+N
twom = r*(r-1)*b*b+2*r*b*N+2*e
print("exact Turan deficit minus F:", s.factor(c*n*n-twom-(N*N/2-2*e)))

# Completely integer cone verification. M[0] compares the first majorant
# to (N^2-4e)/3. For each of five rotations M[odd] does the same for
# the star majorant; M[even]>0 implies M[odd]>0 by adding a square.
@cache
def M(a):
    N = sum(a)
    e = sum(a[i]*a[(i+1)%5] for i in range(5))
    h = sum(a[i]*a[(i+2)%5] for i in range(5))
    L = 400*(N*N-4*e)
    out = [L-75*sum(v*v for v in a)-15*e-96*h]
    for k in range(5):
        A,B,u,t,v = a[k:]+a[:k]
        d = L-1200*u*v-300*t*(A+B+u+v)
        out.extend((d,d-400*(A+u-B-v)**2))
    return tuple(out)

def add(v,w):
    return tuple(x+y for x,y in zip(v,w))

@cache
def polar(v,w):
    return tuple(z-x-y for z,x,y in zip(M(add(v,w)),M(v),M(w)))

def proof(T,depth=0):
    global largest
    largest = max(largest, *(max(v) for v in T))
    forms = zip(*(polar(v,w) for v,w in combinations_with_replacement(T,2)))
    if any(min(entries)>=0 for entries in forms):
        return 1,depth
    assert depth < 15, T
    pairs = [(i,j) for i in range(5) for j in range(i+1,5)]
    def distance(pair):
        i,j = pair
        v,w = T[i],T[j]
        V,W = sum(v),sum(w)
        return F(sum((W*x-V*y)**2 for x,y in zip(v,w)), (V*W)**2)
    i,j = max(pairs,key=distance)
    ray = add(T[i],T[j])
    g = gcd(*ray)
    ray = tuple(z//g for z in ray)
    children = [proof(T[:k]+(ray,)+T[k+1:],depth+1) for k in (i,j)]
    return sum(z[0] for z in children),max(z[1] for z in children)

results = []
largest = 0
for p in permutations(range(5)):
    if p[0]!=0 or p[1] not in (1,2):
        continue
    rays = tuple(tuple(int(j in p[:k]) for j in range(5)) for k in range(1,6))
    result = proof(rays)
    results.append(result)
    print("order", ''.join(map(str,p)), "leaves/depth", result)
print("exact full-family cone check:",len(results),"order cones;",
      sum(z[0] for z in results),"certified leaves; depth",max(z[1] for z in results),
      "largest integer ray entry",largest)
```
