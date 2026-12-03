```python
from collections import Counter
from math import comb
import sympy as s

# Exact exponential-polynomial tail certificate for the sharp margin itself.
# After h>=5 the eigenvalue-zero transient has expired. At grade k an
# eigenvalue can contribute multiplicity 5-k, by lifting with h^j, j<=4-k.
H = 512
modes = {2:3, 3:4, 4:1, 5:2, 10:3, 12:1, 21:2, 36:1}
x = s.symbols('h')
gamma = []
F = {(0,0):1}
for h in range(H+1):
    gamma.append([F.get((4,j),0) for j in range(3)])
    if h == H:
        break
    nxt = Counter()
    for (k,j),v in F.items():
        a,p,q = 2*h+1-2*k,2*j,k-2*j
        for K,J,w in ((k,j-1,comb(p,2)),(k,j,4*p*q+3*k),(k,j+1,8*q*(q-1)),
                      (k+1,j,a+(a+1)*p),(k+1,j+1,4*(a+1)*q),
                      (k+2,j+1,comb(a,2))):
            if w and K<=4:
                nxt[K,J] += w*v
    F = nxt
assert gamma[4] == [1,418,856]

# Fit all three columns at once in the known annihilator basis, using
# consecutive values h=5,...,21. Polynomial coefficients are in the h basis.
keys = [(b,r) for b,m in modes.items() for r in range(m)]
M = s.Matrix([[b**h*h**r for b,r in keys] for h in range(5,5+len(keys))])
C = M.inv()*s.Matrix(gamma[5:5+len(keys)])
cols = [{b:s.Poly(sum(C[i,j]*x**r for i,(l,r) in enumerate(keys) if l==b),x)
         for b in modes} for j in range(3)]
for j in range(3):
    for h in (22,23,32,64):
        assert sum(b**h*p.eval(h) for b,p in cols[j].items()) == gamma[h][j]

def product(P,Q):
    R = {}
    for b,f in P.items():
        for c,g in Q.items():
            R[b*c] = R.get(b*c,s.Poly(0,x))+f*g
    return R
Vraw = product(cols[0],cols[2])
Wraw = product(cols[1],cols[1])
V = {b:4*p for b,p in Vraw.items() if not p.is_zero}
W = {b:Wraw[b]-36*Vraw[b] for b in Wraw if Wraw[b]!=36*Vraw[b]}

# If f(h)=c*h^m*lambda^h + ..., bound every omitted monomial by absolute
# value relative to the leading term. Once decreasing, these relative error
# bounds hold on the entire tail, not just at the computed endpoint.
def bound(P,H0):
    lam = max(P)
    m,c = P[lam].degree(),P[lam].LC()
    err = s.Integer(0)
    for b,p in P.items():
        for (r,),v in p.terms():
            if (b,r)==(lam,m):
                continue
            if r>m and s.Rational(b,lam)*s.Rational(H0+1,H0)**(r-m)>1:
                return None
            err += abs(v/c)*s.Integer(H0)**(r-m)*s.Rational(b,lam)**H0
    return err
for name,P in (("W",W),("V",V)):
    b = max(P)
    print(name,"dominant base, degree, leading coefficient:",
          b,P[b].degree(),P[b].LC())
lead = W[max(W)].LC()/V[max(V)].LC()
print("leading constant for R-9:",lead)
for B in (16,32,64,100,128,256,512):
    ew,ev = bound(W,B),bound(V,B)
    if ew is None or ev is None:
        continue
    print("B",B,"ceilings for 1000*relative errors W,V:",
          s.ceiling(1000*ew),s.ceiling(1000*ev))
    if max(ew,ev)<s.Rational(1,5):
        # Ratio of the two error envelopes gives a strict upper bound on
        # (R_{h+1}-9)/(R_h-9) for every h>=B.
        q = s.Rational(9,4)*s.Rational(B+1,B)**2*s.Rational(49,144)
        assert q<1
        print("uniform contraction bound for h>=B:",q)
        break
else:
    raise ArithmeticError("tail certificate failed")
R = [s.Rational(b*b,4*a*c) for a,b,c in gamma[4:B+1]]
print("finite prefix [4,B]: counts above 9, strictly decreasing steps:",
      sum(1 for r in R if r>9),sum(1 for u,v in zip(R,R[1:]) if u>v))
print("first margin:",R[0])
```
