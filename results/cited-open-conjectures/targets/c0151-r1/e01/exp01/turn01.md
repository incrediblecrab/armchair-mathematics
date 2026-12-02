```python
from itertools import product
from fractions import Fraction
import numpy as np
import sympy as sp

r,b,p,q,t,x = sp.symbols("r b p q t x")
E = sp.Matrix([[(r-1)*b,2*p,2*q,t], [r*b,p,q,0],
               [r*b,p,0,t], [r*b,0,2*q,0]])
f = E.charpoly(x).all_coeffs()
coeff = sp.lambdify((r,b,p,q,t), f, "math")
print("even polynomial coefficients:", f)
print("odd polynomial: x^2+p*x-p*q")

# Floating point proposes intervals only. Integer signs at their endpoints
# prove the presence of distinct roots. There are exactly three positives:
# weighted C5 has inertia (3,2), and the unweighted ordinary-cell Schur
# complement is (r-1)-5*r/2 < 0; positive cell scaling preserves inertia.
scale = 2**24
def bracket(C, estimate):
    k = int(np.floor(estimate*scale))
    def signval(h):
        v, d = C[0], 1
        for c in C[1:]:
            d *= scale
            v = v*h + c*d
        return v
    for w in (1, 4, 32, 256):
        L,H = max(0,k-w),k+w+1
        vl,vh = signval(L),signval(H)
        if vl == 0: return L,L
        if vh == 0: return H,H
        if vl*vh < 0: return L,H
    raise ArithmeticError((C,estimate))

def cert(R,B,P,Q,T):
    C = list(map(int,coeff(R,B,P,Q,T)))
    z = np.sqrt([R*B,2*P,2*Q,T])
    M = np.array([[(R-1)*B,z[0]*z[1],z[0]*z[2],z[0]*z[3]],
                  [z[0]*z[1],P,np.sqrt(P*Q),0],
                  [z[0]*z[2],np.sqrt(P*Q),0,np.sqrt(2*Q*T)],
                  [z[0]*z[3],0,np.sqrt(2*Q*T),0]])
    ev = np.linalg.eigvalsh(M)[-2:]
    I = [bracket(C,v) for v in ev]
    assert 0 < I[0][0] <= I[0][1] < I[1][0]
    odd = 2*P*Q / (P + np.sqrt(P*P+4*P*Q))
    I.append(bracket([1,P,-P*Q],odd))
    n = R*B+2*P+2*Q+T
    K = (scale*n)**2
    return tuple(Fraction((R+2)**2*sum(j[h]**2 for j in I) -
                          (R+1)**2*K,K) for h in (0,1))

for R in (1,2,3,5,12,64):
    top, top_upper, count, neg = None, None, 0, 0
    for B in (1,4,16,64,256):
        vals = sorted({1, max(1,B//4), max(1,B//2), max(1,B-1), B,B+1,2*B,4*B})
        for P,Q,T in product(vals, repeat=3):
            L,H = cert(R,B,P,Q,T)
            count += 1
            neg += H < 0
            if top is None or L > top[0]:
                top = (L,H,(B,P,Q,T))
            top_upper = H if top_upper is None else max(top_upper,H)
            if L > 0:
                print("VIOLATION:",R,B,(P,P,Q,T,Q),L,H)
                raise SystemExit
    print("r",R,"tested",count,"certified negative",neg,
          "best (b,p,q,t)",top[2],"certified range for max D/n^2",
          str(top[0]),str(top_upper),flush=True)
```
