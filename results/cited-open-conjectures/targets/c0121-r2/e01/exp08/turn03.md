```python
from collections import defaultdict
from functools import reduce
from itertools import product
from math import gcd
import sympy as sp
from sympy.polys.rings import ring

R, y, P, Q, X, W = ring("y,P,Q,X,W", sp.ZZ)
one = R.one
blocks = terms = 0

for r,u,v in product(range(4), repeat=3):
    N = ((one+y*(P+X)*(Q+X))**r *
         ((one+P)*(one+y*P*(Q+X)))**u *
         ((one+Q)*(one+y*Q*(P+X)))**v)
    K = (W+y)**r * (W+P+y)**u * (W+Q+y)**v
    for h in range(r+u+v+1):
        # W homogenizes the previous identity. Fixing D,z now fixes Q,W
        # exponents, so extracting those coefficients also tests b-slices.
        data = {(0,h+u-B,h+v-D,B+D+z-2*h,r+h-z): f
                for (H,B,D,z,_),f in N.items() if H == h}
        assert all(min(key) >= 0 and sum(key) == r+u+v+h for key in data)
        lhs = R.from_dict(data)
        Kh = R.from_dict({(0,i,j,k,w): f for (H,i,j,k,w),f in K.items() if H == h})
        rhs = (P+X)**u*(Q+X)**v*Kh
        assert (lhs*(W+P)**max(u-h,0)*(W+Q)**max(v-h,0) ==
                rhs*(W+P)**max(h-u,0)*(W+Q)**max(h-v,0))
        blocks += 1
        terms += len(data)
print("Homogeneous identity: verified blocks and coefficient mappings:", blocks, terms)

# Independent check on the three original Ptolemy numerators without reducing S,T.
L,a,b,c,d,x,s,t = ring("a,b,c,d,x,s,t", sp.ZZ)
r,m,l = 4,4,3
N = ((a*c+(b+x)*(d+x))**r *
     ((1+b)*(a*c+b*(d+x))+c*s*x)**m *
     ((1+d)*(a*c+d*(b+x))+a*t*x)**l)
den = (r+l,m,r+m,l,r+m+l,m,l)
laurent = [(tuple(k-d0 for k,d0 in zip(key,den)),int(f)) for key,f in N.items()]
Z = sp.Symbol("Z")
verified = set()
print("M=p16^4 p36^4 p18^3: direction, nonempty slices, nonsingletons, max span")
for j,name in enumerate(("a","b","c","d","x","s","t")):
    groups = defaultdict(dict)
    for k,f in laurent:
        groups[k[:j]+k[j+1:]][k[j]] = f
    multi = span = 0
    for row in groups.values():
        lo,hi = min(row),max(row)
        span = max(span,hi-lo)
        if hi == lo:
            continue
        multi += 1
        seq = tuple(row.get(z,0) for z in range(lo,hi+1))
        assert all(seq) and all(b*b >= a*c for a,b,c in zip(seq,seq[1:],seq[2:]))
        g = reduce(gcd,seq)
        primitive = tuple(f//g for f in seq)
        primitive = min(primitive,primitive[::-1])
        if primitive not in verified:
            squarefree = sp.Poly.from_list(primitive[::-1], gens=Z).sqf_part()
            assert squarefree.count_roots(-sp.oo,0) == squarefree.degree()
            verified.add(primitive)
    print(name,len(groups),multi,span)
print("Distinct nonsingleton slice shapes certified real-negative-rooted by Sturm",
      "(modulo scaling, shift and reversal):", len(verified))
```
