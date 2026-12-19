```python
from fractions import Fraction
from itertools import product
from math import comb, factorial
import sympy as S

# Cut off the initial horizontal step of each of the two diagonal rows in
# the row-path determinant. Their labels x <= z give 0 <= v=t-z <= u=t-x < t.
# At t=0 the fixed columns have subdiagonal 1 and vanish on/above the diagonal.
# The surviving two-row minor has rows A(w)=binom(w+c,c+e) and
# D(w)=1-ell*binom(w+s,s), in columns w=u and w=v-1.
u, c, e = S.symbols("u c e")
h = c + e

def choose_poly(x, n):
    return S.prod(x-j for j in range(n)) / S.factorial(n)

def linear_functional(P):
    # (-1)^e [t] sum_{u=0}^{t-1} binom(u+c,c+e)*P(u),
    # divided by c!*e!/(c+e+1)!.
    deg = S.degree(P, u)
    ans = 0
    for j in range(deg+1):
        diff = sum((-1)**(j-i)*comb(j,i)*P.subs(u,e+i) for i in range(j+1))
        ans += (-1)**j * choose_poly(e+j,j) * (h+1)/(h+j+1) * diff
    return S.factor(ans)

base = linear_functional(u+1-(u-e)/(h+1))
forms = {}
C, E = S.symbols("C E")
for ell, s in product((0,1), (1,2)):
    correction = linear_functional(choose_poly(u+s,s)*(u/(s+1)-(u-e)/(h+1)))
    R = S.factor(base-ell*correction)
    forms[ell,s] = R
    print("ell,s =", ell, s, " L / (c!*e!/(c+e+1)!) =", R)
    # c >= s: the top row ends at least as far right as row m.
    # ell=1 requires at least one fixed row, so e >= ell.
    num, den = S.fraction(S.factor(R.subs({c:C+s,e:E+ell})))
    if den.subs({C:0,E:0}) < 0:
        num, den = -num, -den
    print("  shifted numerator and denominator have positive constants,",
          "nonnegative coefficients:",
          all(f.subs({C:0,E:0}) > 0 and min(S.Poly(f,C,E).coeffs()) >= 0
              for f in (num,den)))

def predicted(m,a,b):
    cv, ev = m+int(b==1), m-1
    s, ell = 1+int(m%3==b), int((m-1)%2==a)
    q = forms[ell,s].subs({c:cv,e:ev})
    return Fraction(int(S.numer(q))*factorial(cv)*factorial(ev),
                    int(S.denom(q))*factorial(cv+ev+1))

# Independent transfer on the central fence; do not use the determinant here.
import numpy as np
def transfer(m,a,b,k):
    v = np.arange(k, dtype=object)
    tri = v[:,None] <= v[None,:]
    A = np.where(tri, k-v if b==1 else 1, 0).astype(object)
    for i in range(1,m):
        B = (A.cumsum(axis=1)[:,::-1].cumsum(axis=1)[:,::-1]
             if (i+1)%3==b else A.sum(axis=1)[:,None])
        B = np.where(tri,B,0)
        A = (B[::-1,:].cumsum(axis=0)[::-1,:].cumsum(axis=0)
             if i%2==a else B.sum(axis=0)[None,:])
        A = np.where(tri,A,0)
    return int(A.sum(axis=0) @ (k-v))

checked = 0
for m,a,b in product(range(6,13),range(2),range(3)):
    d = 2*m+1+sum(i%2==a for i in range(1,m))+sum(i%3==b for i in range(1,m+1))
    L = sum(Fraction((-1)**(k-1)*comb(d,k)*transfer(m,a,b,k),k)
            for k in range(1,d+1))
    assert predicted(m,a,b) == L, (m,a,b,predicted(m,a,b),L)
    checked += 1
print("exact transfer agreements:", checked)
assert predicted(30,0,1) == Fraction(1,7214139475456546864)
for m in (6,7,8,9,10,11,30):
    beta = Fraction(factorial(m)**2, factorial(2*m+1))
    print("m =", m, " L / Beta(m+1,m+1), in lexicographic (a,b) order:",
          [str(predicted(m,a,b)/beta) for a,b in product(range(2),range(3))])
```
