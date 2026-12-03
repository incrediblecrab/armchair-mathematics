```python
import sympy as S
import numpy as np
from itertools import product
from math import comb
from scipy.optimize import linprog
from fractions import Fraction

z,u,Y = S.symbols("z u Y")
# After cancelling the hook factors against the denominator of L_beta
# in run 3, C is z^k [s]_z! prod_{h=2}^s [k+h]_z [2k+h+1]_z
# times G(z,z^k,z^s)/(1-z)^3.
G = S.Poly(-(
    Y**2*u**6*z**3*(z+1)**2 - Y**2*(u**5+u**4)*z*(z+1)
    - Y*u**6*(z**4+z**3) + Y*u**5*(-z**4-z**3+z**2)
    + Y*u**4*(-2*z**3+z**2+2*z)
    + Y*u**3*(-2*z**3-z**2+2*z)
    + Y*u**2*(-z**2+z+1) + Y*u*(z+1)
    + u**3*(z**3+2*z**2) + u**2*(z**2-z-1)
    + u*(z**2-2) - 1), z,u,Y)
print("G(1,u,1) =",S.factor(G.as_expr().subs({z:1,Y:1})),flush=True)
print("G expanded about Y=1 (coefficients of (1-Y)^i):",
      [S.factor((-1)**i*S.diff(G.as_expr(),Y,i).subs(Y,1)/S.factorial(i))
       for i in range(3)],flush=True)

def reduced(s,k):
    A=[0]*(6*k+2*s+6)
    for (a,b,c),v in G.terms():
        A[a+k*b+s*c]+=int(v)
    for _ in range(3):
        for i in range(1,len(A)): A[i]+=A[i-1]
    assert not any(A[-3:])
    while A and not A[-1]: A.pop()
    return A

bad=[]; gaps=[]; count=0; smallest=None
for s,k in product(range(1,51),range(1,81)):
    a=reduced(s,k)
    count+=len(a)
    m=min(a)
    if m<0 and len(bad)<5: bad.append((s,k,a.index(m),m))
    if m==0 and len(gaps)<5: gaps.append((s,k,a.index(0)))
    if smallest is None or m<smallest: smallest=m
print("reduced cores: 4000 cases, coefficients, minimum, negatives, gaps:",
      count,smallest,bad,gaps,flush=True)

# Search for a proof, not an approximate sign test: nonnegative sums of
# monomials times (1-z)^i (1-u)^j (1-Y)^l with i+j+l=3.
# The LP only locates a candidate. Verify every coefficient over Q.
dims=tuple(map(int,G.degree_list()))
mons=list(product(*(range(n+1) for n in dims)))
idx={e:i for i,e in enumerate(mons)}
rhs=np.array([int(G.coeff_monomial(e)) for e in mons])
cols=[]; desc=[]
for d in product(range(4),repeat=3):
    if sum(d)!=3 or any(v>n for v,n in zip(d,dims)): continue
    for p in product(*(range(n-v+1) for n,v in zip(dims,d))):
        col=np.zeros(len(mons),dtype=int)
        for t in product(*(range(v+1) for v in d)):
            pos=tuple(i+j for i,j in zip(p,t))
            col[idx[pos]]=((-1)**sum(t)*comb(d[0],t[0])*
                           comb(d[1],t[1])*comb(d[2],t[2]))
        cols.append(col); desc.append((p,d))
A=np.column_stack(cols)
res=linprog(np.ones(len(cols)),A_eq=A,b_eq=rhs,bounds=(0,None),method="highs")
print("cube-difference certificate search:",res.message,flush=True)
if res.success:
    sol=[Fraction(float(x)).limit_denominator(10**5) for x in res.x]
    terms=[(desc[i],v) for i,v in enumerate(sol) if v]
    assert min(sol)>=0 and all(sum(v*int(cols[i][j]) for i,v in enumerate(sol) if v)
                               ==int(rhs[j]) for j in range(len(rhs)))
    print("verified exact terms, denominators:",len(terms),
          sorted({v.denominator for _,v in terms}))
    for d in sorted({d for ((p,d),v) in terms}):
        f=S.factor(sum(S.Rational(v.numerator,v.denominator)*z**p[0]*u**p[1]*Y**p[2]
                       for ((p,h),v) in terms if h==d))
        print("difference powers",d,"positive shift polynomial",f)
```
