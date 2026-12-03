```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import gcd
import sympy as sp

def forms(t):
    q = 2*t
    return [(1,0,0,0,0),(0,1,0,0,0),(0,-q,1,0,0),(1,-q-1,1,0,0),
            (0,-q-1,0,1,0),(0,0,-q,0,1),(0,0,0,-q,1),
            (t,q,0,-q-1,1),(0,q,-t,t-q-1,1)]

def det(A):
    if len(A)==1: return A[0][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in A[1:]])
               for j,x in enumerate(A[0]) if x)
def cross(t,I):
    F = forms(t)
    return tuple((-1)**j*det([F[i][:j]+F[i][j+1:] for i in I]) for j in range(5))
def differences(v):
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]
def add(x,y): return tuple(a+b for a,b in zip(x,y))

def six(t,r):
    b,c,z,v,n,e = r
    q,s,K = 2*t,3*t,4*t*t+2*t+1
    m,h,u,a = q*q*K,t*b,b+z,t*b+n
    def p(x): return x*(x-e)*(x-2*e)
    return ((a-e)*(a-2*e)*(a-3*e)-p(h)-q*s*p(u)-q*(K-s)*p(v)
            +3*s*b*(b-e)*(e-a+h+q*u)
            +3*c*(c-e)*(m*(e-a)+q*q*(q+1)*(s*u+(K-s)*v))
            -2*q*(s*b*(b+e)*(b-e)+m*c*(c+e)*(c-e)))

# Fixed oriented matroid: maximal minors have degree <= 5.
minor = Counter()
for I in combinations(range(9),5):
    d = list(differences([det([forms(t)[i] for i in I]) for t in range(4,10)]))
    assert not any(d) or (d[0]!=0 and all(x*d[0]>=0 for x in d))
    minor['nonzero' if any(d) else 'zero'] += 1
base = {}
for I in combinations(range(9),4):
    for sign in (-1,1):
        r = tuple(sign*x for x in cross(4,I))
        if any(r) and all(sum(x*y for x,y in zip(f,r))>=0 for f in forms(4)):
            base.setdefault(tuple(x//gcd(*r) for x in r),(I,sign))
ids = [(r,k) for r in base for k in ([0,1] if r[3] else [0])]
triples = list(combinations_with_replacement(range(len(ids)),3))
values = [[] for _ in triples]
for t in range(4,22):
    rr = []
    for r,k in ids:
        I,sign = base[r]
        w = tuple(sign*x for x in cross(t,I))
        rr.append(w+(k*w[3],))
    f = [six(t,x) for x in rr]
    g = {(i,j):six(t,add(rr[i],rr[j])) for i,j in
         combinations_with_replacement(range(len(rr)),2)}
    for (i,j,k),vs in zip(triples,values):
        vs.append(six(t,add(add(rr[i],rr[j]),rr[k]))
                  -g[i,j]-g[i,k]-g[j,k]+f[i]+f[j]+f[k])
zeros = []
for ijk,vs in zip(triples,values):
    ds = list(differences(vs))
    assert min(ds)>=0  # degree <= 3*4+5 = 17
    if not any(ds): zeros.append([ids[i] for i in ijk])
print("minors",dict(minor),"base/extended rays",len(base),len(ids),
      "triples",len(values),"strictly positive at t=4",sum(v[0]>0 for v in values),
      "identically zero triples",zeros)

# Remaining face v=0 implies c=0. Here n>=q*z and b,z,n are integral.
t,b,z,n,X,Y,Z = sp.symbols("t b z n X Y Z")
q,s,h = 2*t,3*t,t*b
def B2(x): return x*(x-1)/2
def B3(x): return x*(x-1)*(x-2)/6
signed = ((n-1)*(B2(h)-s*B2(b))+h*B2(n-1)+B3(n-1)
          -q*s*(b*B2(z)+B3(z)))
assert sp.expand(six(t,(b,0,z,0,n,1))-6*signed)==0
assert sp.expand(six(t,(b,0,0,0,0,0)))==0
print("z=0, coefficient of n-1 in binomial expansion:",
      sp.factor(B2(h)-s*B2(b)))
# z>=1: polynomial certificate in X=t-4, Y=z-1, Z=n-q*z, b.
positive = sp.Poly((6*signed).subs(n,q*z+Z).subs({t:X+4,z:Y+1}),X,Y,Z,b)
assert all(c>0 for c in positive.coeffs())
print("v=0,z>=1: number/minimum of nonzero monomial coefficients",
      len(positive.terms()),min(positive.coeffs()),"constant",positive.TC())
```
