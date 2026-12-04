```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, permutations, combinations_with_replacement
from math import gcd
from functools import reduce
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

# Three meridian squares, six antipodal pairs. In meridian j the two
# representatives are c*z+s*e_j and -s*z+c*e_j, with e_j an equatorial trine.
# Seek a single one-bit simulation valid for ALL measurement axes, not just
# the block axes. A table assigns signs to the six representatives and the
# opposite signs to their antipodes. Negating the table is a decoder relabel.
G=[(1,)+w for w in product((-1,1),repeat=5)]
def canonical(v):
    pairs=tuple(zip(v[::2],v[1::2]))
    return min(tuple(sorted(pairs)),tuple(sorted((-a,-b) for a,b in pairs)))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
orb=defaultdict(list)
for w in G:
    orb[canonical(w)].append(w)
groups=list(orb.values())

# Every facet normal of a full-dimensional sign-table zonotope is given by
# minors of five independent sign columns. Each 5x5 sign determinant is a
# multiple of 16, and Hadamard gives 5^(5/2)<64, so primitive entries are <=3.
# If some orbit weights vanish, the same inequalities still suffice by
# adding epsilon to every weight and taking epsilon down to zero.
patterns=[]
normals=set()
for v in combinations_with_replacement(range(4),6):
    if reduce(gcd,v,0)!=1:
        continue
    zeros=[w for w in G if not dot(v,w)]
    if len(zeros)<5 or Matrix(zeros).rank()!=5:
        continue
    patterns.append(v)
    for p in set(permutations(v)):
        for signs in product(*[((1,-1) if a else (1,)) for a in p]):
            normals.add(canonical(tuple(a*b for a,b in zip(p,signs))))
V=[tuple(x for pair in v for x in pair) for v in sorted(normals)]
H=np.array([[6*sum(abs(dot(v,w)) for w in group)//len(group)
             for group in groups] for v in V],dtype=np.int64)
print("facet patterns, reduced normals, table orbits:",patterns,len(V),len(groups))

D=1<<34
@lru_cache(None)
def geometry(h):
    p,q=h.numerator,h.denominator
    C,S,L=q*q-p*p,2*p*q,q*q+p*p
    A2,B=[],[]
    for v in V:
        va,vb=v[::2],v[1::2]
        A=C*sum(va)-S*sum(vb)
        b=[S*a+C*d for a,d in zip(va,vb)]
        A2.append(4*A*A)
        B.append(2*(3*sum(x*x for x in b)-sum(b)**2))
    return L,A2,B

@lru_cache(None)
def proposal(h,x):
    # x=t^2. The LP only proposes dyadic table masses; all acceptance is exact.
    L,A,B=geometry(h)
    if h==0 and x==0:
        k=[sum(all(w[j]==1 for j in (0,2,4)) for w in group) for group in groups]
        assert sum(k)==8
        w=np.array([D*z//8 for z in k],dtype=np.int64)
    else:
        s=float(x)
        rhs=6*np.sqrt(np.array(A)+s*np.array(B))/((2+s)*L)
        sol=linprog(np.ones(len(groups)),A_ub=-H,b_ub=-rhs,
                    bounds=(0,None),method="highs")
        assert sol.success
        w=np.floor(D*np.maximum(0,sol.x)).astype(np.int64)
        extra=D-int(w.sum())
        if extra<0:
            return None
        w+=extra//len(groups)
        w[:extra%len(groups)]+=1
    assert min(w)>=0 and w.sum()==D
    return tuple(map(int,H@w))

def valid(h,i,q):
    # Affinely interpolate (2+x)*p_orbit between x=i/q and (i+1)/q.
    # Check every squared support inequality at its actual quadratic minimum.
    l,r=proposal(h,F(i,q)),proposal(h,F(i+1,q))
    if l is None or r is None:
        return False
    L,A,B=geometry(h)
    for u,v,a,b in zip(l,r,A,B):
        u*=L*(2*q+i)
        v*=L*(2*q+i+1)
        k=v-u
        constant=u*u-36*D*D*q*(q*a+i*b)
        linear=2*u*k-36*D*D*q*b
        sq=k*k
        if constant<0 or constant+linear+sq<0:
            return False
        if -2*sq<linear<0 and 4*sq*constant<linear*linear:
            return False
    return True

def cover(h,i=0,q=1):
    if valid(h,i,q):
        return [(i,q)], []
    if q==256:
        return [],[(i,q)]
    a,b=cover(h,2*i,2*q)
    c,d=cover(h,2*i+1,2*q)
    return a+c,b+d

for h in map(F,("0","1/128","1/64","1/32","1/16","1/12","1/8","1/6",
                "1/5","1/4","3/10","1/3","3/8","2/5","5/12")):
    cert,fail=cover(h)
    print("square half-angle tangent",h,"certified t^2 length",
          sum(F(1,q) for i,q in cert),"pieces",len(cert),
          "unresolved 1/256 cells",len(fail),[i for i,q in fail[:12]])
```
