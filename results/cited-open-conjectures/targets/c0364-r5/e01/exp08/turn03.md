```python
import sympy as S
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

A,B,D,R,E,u,v,h2,h3,h4,f = X = S.symbols("A B D R E u v h2 h3 h4 f")
t = E-u-v
h5 = D-h2-h3-h4
W = 2*A+B
# A=Ma, B=Mb, D=Md, R=Mr, E=M. u,v,t are the deficits of
# the <=2 prefixes in rows 3,4,5; h_i are the deficits of the 1s.
T = [(W,0,0,0),
     (A-h2,A+B+h2,0,0),
     (A-h3,A-u+h3,B+u,0),
     (A-h4,A-v+h4,B+v-f,f),
     (A-h5,A-t+h5,B+t-R+f,R-f)]
mu = (6*A+B-D,4*A+B+D-E,3*B+E-R,R)
assert all(S.expand(sum(row)-W)==0 for row in T)
assert all(S.expand(sum(row[j] for row in T)-mu[j])==0 for j in range(4))

def endpoints(A,B,R,u,v,t):
    return [0,B-A+u,R-B-t], [A,B+u,B+v,R,R-B+A-v,2*B+u+v-R]

params = [A-B,B-E,E,D,A-D,R,3*B+E-2*R]
raw = params + [z for row in T for z in row]
for i in range(1,5):
    for j in range(1,5):
        raw.append(A+sum(T[i-1][:j-1])-sum(T[i][:j]))
for i in range(5):
    for j in range(1,4):
        raw.append(sum(row[j-1] for row in T[:i])-sum(row[j] for row in T[:i+1]))
lo,hi = endpoints(A,B,R,u,v,t)
reduced = (params + [u,v,t,h2,h3,h4,h5,u-h2,v-h3,t-h4]
           + [f-z for z in lo] + [z-f for z in hi])

def vectors(exprs):
    return set(tuple(int(S.expand(e).coeff(x)) for x in X) for e in exprs)-{(0,)*len(X)}

def implies(src, dst):
    # Floating point only locates a proposed Farkas certificate.
    # Accept it only after exact rational nonnegativity and equality checks.
    rows = sorted(vectors(src))
    mat = np.array(rows,dtype=float).T
    tested = 0
    for goal in sorted(vectors(dst)-set(rows)):
        sol = linprog(np.ones(len(rows)),A_eq=mat,b_eq=goal,bounds=(0,None),method="highs")
        assert sol.success, goal
        q = [Fraction(float(x)).limit_denominator(10000) for x in sol.x]
        assert min(q)>=0 and all(sum(k*r[j] for k,r in zip(q,rows))==g
                                  for j,g in enumerate(goal)), goal
        tested += 1
    return tested

print("exact nontrivial implications, raw -> reduced and reduced -> raw:",
      implies(raw,reduced),implies(reduced,raw),flush=True)

# For E=1 exactly one among u,v,t is 1. The h's have one choice
# when d=0 and two choices when d>=1, independently of f.
j,k,s = S.symbols("j k s")
def nonneg(e, syms):
    return all(c>=0 for c in S.Poly(S.expand(e),*syms).coeffs())
def extreme(lst, direction):
    return next(z for z in lst if all(nonneg(direction*(z-y),(j,k,s)) for y in lst))

# Each row here is a whole unbounded chamber; j,k,s are nonnegative.
small_b = j+k
big_b = 1+2*j+k
for tag,aa,bb,rr,pred in [
    ("r<=b, a>b",small_b+1+s,small_b,j,[j+1,j+1,j+1]),
    ("r<=b, a=b",small_b,small_b,j,[j,j,j+1]),
    ("r>b, a>=b",big_b+s,big_b,big_b+1+j,[k+1]*3)]:
    counts = []
    for U,V,Z in ((1,0,0),(0,1,0),(0,0,1)):
        lo,hi = endpoints(aa,bb,rr,U,V,Z)
        n = extreme(hi,-1)-extreme(lo,1)+1
        counts.append(S.expand(extreme([0,n],1)))
    assert all(S.expand(z-y)==0 for z,y in zip(counts,pred))
    print(tag,"d=0 branch counts for deficits in rows 3,4,5:",counts,
          "sum",S.expand(sum(counts)),flush=True)

# At c1=3 we must have d=0 and either (a>b,r=0) or 2r=3b+1.
# Check every nonnegative u,v,t at EVERY scale, not just vertices.
U,V,Z,S1,S2 = syms = S.symbols("U V Z S1 S2")
e = U+V+Z
for tag,aa,bb,rr,ff in [
    ("a>b, r=0",2*e+S1+S2,e+S1,0,0),
    ("2r=3b+1",e+2*S1+S2,e+2*S1,2*e+3*S1,U+V+S1)]:
    lo,hi = endpoints(aa,bb,rr,U,V,Z)
    assert all(nonneg(ff-x,syms) for x in lo) and all(nonneg(x-ff,syms) for x in hi)
    assert any(S.expand(ff-x)==0 for x in lo) and any(S.expand(x-ff)==0 for x in hi)
    print(tag,"unique f =",ff,"for each weak composition U+V+Z=M; count = binomial(M+2,2)")
```
