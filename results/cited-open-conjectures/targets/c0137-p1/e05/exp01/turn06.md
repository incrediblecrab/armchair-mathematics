```python
from fractions import Fraction as Q
from itertools import product
from math import gcd
from collections import Counter
import numpy as np
import sympy as s

# Close the n=2 edge case of the same unequal-degree sextic search.
# For m>=3 and t>=0, each conjugate pair of roots of Phi_m gives
# |-1-t-zeta|^2 = t^2+(1+t)|1+zeta|^2. Consequently
# Phi_m(-1-t) >= (1+t)^(phi(m)/2)*Phi_m(-1) >= 1+t.
# Thus Phi_m+x+1 has no real roots, so the same catalogue applies.

x = s.Symbol("x")
L = Q(71,100)
assert L/(1-L**2) + Q(100,357)*L**3/(1-L**6) < Q(157,100)
U = 1/L**2

def inside(f,r):
    a,b = r.numerator,r.denominator
    h = [v*a**(6-i)*b**i for i,v in enumerate(f)]
    while len(h)>1:
        A,B = h[0],h[-1]
        if abs(B)>=abs(A):
            return False
        t = [A*h[i]-B*h[-1-i] for i in range(len(h)-1)]
        k = gcd(*t)
        h = [v//k for v in t]
    return True

def catalogue():
    V = [(v,w,1/(v*w)) for v,w in product((L,U),repeat=2)
         if L<=1/(v*w)<=U]
    A,B,C,E,D,H = [int(max(2*sum(t**k for t in vs) for vs in V))
                    for k in (1,2,3,-1,-2,-3)]
    for a,e in product(range(-A,A+1),range(-E,E+1)):
        for b in range((a*a-B+1)//2,(a*a+B)//2+1):
            for d in range((e*e-D+1)//2,(e*e+D)//2+1):
                if (a,b)==(e,d):
                    continue
                v,w = -a**3+3*a*b,-e**3+3*e*d
                for c in range(max((v-C+2)//3,(w-H+2)//3),
                               min((v+C)//3,(w+H)//3)+1):
                    f=(1,a,b,c,d,e,1)
                    neg=(1,-a,b,-c,d,-e,1)
                    if f>neg or 2+b+d<=abs(a+c+e):
                        continue
                    if inside(f,U) and inside(f[::-1],1/L):
                        P=s.Poly.from_list(f,x,domain=s.ZZ)
                        if P.count_roots(-s.oo,s.oo)==0 and P.is_irreducible:
                            yield f
                            if neg!=f:
                                yield neg

F = sorted(catalogue())
assert len(F)==len(set(F))==550
counts = {k:sum(inside(f,Q(k,100)) for f in F) for k in range(104,110)}
print("Catalogue members strictly inside k/100:",counts,flush=True)
r = Q(max(k for k,c in counts.items() if not c),100)
q = 1/r
low = 1-q**121/(1-q*q)
assert low>0
for d in range(1,121,2):
    low *= 1-q**d
# At an exterior conjugate of modulus >=r, reciprocity requires
# q^g >= low^2: every interior cyclotomic modulus lies in [low,1/low].
a,b = 0,2000
assert q**b < low**2
while b-a>1:
    k=(a+b)//2
    if q**k < low**2:
        b=k
    else:
        a=k
print("Certified minimum house >=",r,"and all-index necessary gap <=",a,flush=True)

# For n=2 the gap is phi(m)-1. The elementary bound phi(m)^2>=m/2
# follows multiplicatively, as phi(p^e)^2/p^e>=1 except at p^e=2.
limit = 2*(a+1)**2
phi = np.arange(limit+1,dtype=np.int64)
for p in map(int,s.primerange(2,limit+1)):
    phi[p::p] -= phi[p::p]//p
indices = [int(m) for m in np.flatnonzero(phi<=a+1) if m>=3]
print("Exhaustive indices m:",len(indices),"largest:",max(indices),flush=True)

points = (-1,1,2,-2,3)
def horner(f,t):
    v=0
    for c in f:
        v=v*t+c
    return v
tests = [(f,tuple(abs(horner(f,t)) for t in points)) for f in F]
assert all(all(m>0 for m in mods) for _,mods in tests)

counts = Counter()
hits = []
example = None
for m in indices:
    S = s.Poly(s.cyclotomic_poly(m,x,polys=True),x,domain=s.ZZ) + s.Poly(x+1,x)
    if S.degree()<=6:
        continue  # quotient must be monic of positive degree and constant 2
    vals = [int(S.eval(t)) for t in points]
    for f,mods in tests:
        counts["tested"]+=1
        for t,val,mod in zip(points,vals,mods):
            if val%mod:
                break
            counts[t]+=1
        else:
            P=s.Poly.from_list(f,x,domain=s.ZZ)
            rem=S.rem(P)
            if rem.is_zero:
                quotient=S.exquo(P)
                fac=quotient.factor_list()
                stripped=[(str(H.as_expr()),j) for H,j in fac[1] if not H.is_cyclotomic]
                hits.append((2,m,f,stripped))
            elif example is None:
                example=(m,f,rem.all_coeffs())

print("Counts surviving successive integer evaluations:",
      [(t,counts[t]) for t in points],"of",counts["tested"])
print("Sample nonzero exact remainder after all evaluations:",example)
print("Exact sextic hits for (2,m), without an index cutoff:",hits)
```
