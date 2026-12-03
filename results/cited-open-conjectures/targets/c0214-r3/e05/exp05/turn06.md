```python
from fractions import Fraction as R
from math import comb, prod
import sympy as sp

N, X, E = sp.symbols("N X E")
kernel = (2*X+E)*(2*X+E-1)/((N-X)*(N+X+E)*(N+X+E-1))
partial = 1/(N-X)-(2*N+E+1)/(N+X+E)+(2*N+E-2)/(N+X+E-1)
assert sp.cancel(kernel-partial) == 0

def residue_check(P, e):
    z = sp.Symbol("z")
    numerator = prod(z+p+e+1 for p in P)
    denominator = prod(z-p for p in P)
    weights = {p:R(prod(p+q+e+1 for q in P),prod(p-q for q in P if q!=p))
               for p in P}
    assert sp.Poly(numerator-denominator-
                   sum(w*prod(z-q for q in P if q!=p) for p,w in weights.items()),z).is_zero

# The same partial fractions prove both the free-start product recursion
# (arbitrary endpoint subsets) and the evaluation of the fixed-start minor.
for e in (0,1):
    for mask in range(1,1<<6):
        residue_check([i for i in range(6) if mask>>i & 1],e)

def product_poly(offsets):
    a = [1]
    for v in offsets:
        a = [x+v*y for x,y in zip([0]+a,a+[0])]
    return a

def reduced(r,s):
    a = [*range(s-1,s+r-2),*range(r-1,r+s-1)]
    b = list(range(-1,r+s-2))
    c = [*range(-2,s-2),*range(-1,r-2)]
    def omit(w,x):
        w=w.copy()
        w.remove(x)
        return w
    A,B,C,U,V = map(product_poly,(a,b,c,omit(c,r-3),omit(c,s-3)))
    return [x-4*y+3*z+r*s*(u+v) for x,y,z,u,v in zip(A,B,C,U+[0],V+[0])]

# Verify equality as polynomials, rather than at a fixed selection of t's:
# remove the common rectangular factor; the two sides then have degree
# at most m=r+s-1. The recurrence for the minor uses only its r endpoints.
def fixed_ratio(t,r,s):
    e=s-r
    n=t+r-2
    acc=R(0)
    for p in range(r):
        w=R(prod(p+q+e+1 for q in range(r)),prod(p-q for q in range(r) if q!=p))
        acc+=w*R((2*p+e)*(2*p+e-1),(n-p)*(n+p+e)*(n+p+e-1))
    return acc

for n in range(12,65):
    r,s=n//2,(n+1)//2
    m=r+s-1
    P=reduced(r,s)
    assert P[-3:]==[0]*3
    for t in range(3,m+4):
        b=prod(range(t-1,t+r+s-2))
        assert sum(x*t**j for j,x in enumerate(P))==b*fixed_ratio(t,r,s)
print("Partial fractions: exact identity; free-minor recursion: all 126 endpoint subsets.")
print("Fixed-start polynomial identity checked in full for every 12 <= n <= 64.")

# A single small Newton certificate for the all-n tail inequality:
# e10(a)>8 e10(|b|). Record all low-order certificate minima together.
def elem(w,k):
    a=[1]+[0]*k
    for x in w:
        for i in range(k,0,-1):
            a[i]+=x*a[i-1]
    return a[k]

for e in (0,1):
    mins=[]
    for k in range(3,11):
        vals=[]
        for r in range(6,6+2*k+1):
            s=r+e
            if k<10:
                vals.append(reduced(r,s)[r+s-1-k])
            else:
                a=[*range(s-1,s+r-2),*range(r-1,r+s-1)]
                b=list(map(abs,range(-1,r+s-2)))
                vals.append(elem(a,10)-8*elem(b,10))
        col=[]
        while vals:
            col.append(vals[0])
            vals=[y-x for x,y in zip(vals,vals[1:])]
        mins.append(min(col))
    print("e =",e,"minimum of each Newton column for k=3,...,10:",mins)
    assert min(mins)>0
```
