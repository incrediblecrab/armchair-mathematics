```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

t,u,A = sp.symbols("t u A")
r = [1, 2-A*t-A-t**2, (A-1)*(t**2-t-1),
     t*(2*A*t**2+A*t-2*A-t**2-2*t),
     A*t*(A*t+A+2*t**2-t-2), A*t*(A*t+A+t**3+t**2-t),
     -A*t**3*(t+1)*(A*t+A-1)]
P = sp.Poly(sum(c*u**i for i,c in enumerate(r)), u,A,t)
terms = [(i+1,h,e,int(c)) for (i,h,e),c in P.terms()]

def stripped(a,k):
    top = max(i*k+h*a+e for i,h,e,c in terms)
    z = [0]*(top+1)
    for i,h,e,c in terms:
        z[i*k+h*a+e] += c
    for _ in range(3):
        for d in range(1,len(z)):
            z[d] += z[d-1]
    assert z[-3:] == [0]*3
    return z[:-3]

count = 0
for s,k in product(range(1,32),range(1,61)):
    a = 3*s-2
    z = stripped(a,k)
    assert z[:k] == [0]*k and z[k:2*k] == [comb(j+2,2) for j in range(k)]
    if min(z[k:]) <= 0:
        print("nonpositive stripped coefficient",s,k,min(z[k:]))
        break
    assert len(z)-1 == 7*k+2*a+2 and z[-1] == 1
    count += len(z)-k
print("strictly positive stripped coefficients in scan:",count,flush=True)
for s in (1,2,4,8):
    a,k = 3*s-2,80
    z = stripped(a,k)
    for h in range(1,a+1):
        v = [0]*(len(z)+h-1)
        window = 0
        for d in range(len(v)):
            window += (z[d] if d<len(z) else 0) - (z[d-h] if 0<=d-h<len(z) else 0)
            v[d] = window
        z = v
    print("s,k",s,k,"C at 7k+j, j=-2,...,2:",z[7*k-2:7*k+3],"top",len(z)-1,flush=True)

# Search for an identity P=sum c_m x^m prod_i(1-x_i)^v_i, |v|=3.
# The LP only proposes witnesses; accept only after exact rational verification.
for ush,ash in [(0,0),(1,1),(0,1),(1,0)]:
    Q = sp.Poly(P.as_expr().subs({u:u*t**ush,A:A*t**ash},simultaneous=True),u,A,t)
    deg = Q.degree_list()
    rows = list(product(*(range(n+1) for n in deg)))
    ix = {m:j for j,m in enumerate(rows)}
    b = [int(Q.coeff_monomial(m)) for m in rows]
    cols,rr,cc,vals = [],[],[],[]
    for v in product(range(4),repeat=3):
        if sum(v)!=3:
            continue
        atom = [(h,(-1)**sum(h)*comb(v[0],h[0])*comb(v[1],h[1])*comb(v[2],h[2]))
                for h in product(*(range(vj+1) for vj in v))]
        for m in product(*(range(n+1-vj) for n,vj in zip(deg,v))):
            j = len(cols)
            cols.append((m,v))
            for h,c in atom:
                rr.append(ix[tuple(m0+h0 for m0,h0 in zip(m,h))]); cc.append(j); vals.append(c)
    mat = coo_matrix((vals,(rr,cc)),shape=(len(rows),len(cols))).tocsr()
    res = linprog(np.ones(len(cols)),A_eq=mat,b_eq=b,bounds=(0,None),method="highs")
    print("shift",ush,ash,"LP",res.message,flush=True)
    if not res.success:
        continue
    cert = [(cols[i],Fraction(float(x)).limit_denominator(100000)) for i,x in enumerate(res.x) if x>1e-8]
    calc = Counter()
    for (m,v),c in cert:
        assert c>0
        for h in product(*(range(vj+1) for vj in v)):
            calc[tuple(m0+h0 for m0,h0 in zip(m,h))] += c*(-1)**sum(h)*comb(v[0],h[0])*comb(v[1],h[1])*comb(v[2],h[2])
    if not all(calc[m]==y for m,y in zip(rows,b)):
        print("not an exact witness")
        continue
    print("exact witness grouped by difference exponents (u,A,t):")
    for v in sorted(set(v for (m,v),c in cert)):
        f = sum(sp.Rational(c.numerator,c.denominator)*u**m[0]*A**m[1]*t**m[2] for (m,w),c in cert if w==v)
        print(v,sp.factor(f))
    break
```
