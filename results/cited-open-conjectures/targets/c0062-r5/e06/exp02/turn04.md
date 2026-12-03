```python
from math import comb, factorial
from fractions import Fraction
import sympy as sp

u,A,t = sp.symbols("u A t")
r = [1, 2-A*t-A-t**2, (A-1)*(t**2-t-1),
     t*(2*A*t**2+A*t-2*A-t**2-2*t),
     A*t*(A*t+A+2*t**2-t-2), A*t*(A*t+A+t**3+t**2-t),
     -A*t**3*(t+1)*(A*t+A-1)]
P = sum(c*u**i for i,c in enumerate(r))
S = (1+t)*(1-t)*(1-A*t)*((t+2)*(1-A*t)+2*(1-A))
assert sp.expand(P.subs(u,1)-S) == 0
G = sp.cancel((P-u**6*S)/(1-u))

# Compress the positive certificate. After these four terms, the residual
# is affine in A, so only its two endpoint values are needed.
Z = t*u**4*(t+1)*(2*u+1)
V = t**2*(3*u**4+7*u**3+9*u**2+6*u+3)
W = t**2*(2*u**2+u+1)*(2*u**2+2*u+1)
H = t**3*(u+1)*(2*u**2+u+1)
rem = G-((1-A)**2*Z+(1-u)*(A*(1-t)*V+(1-A)*W)+(1-u)**2*A*H)
X = sp.cancel(rem.subs(A,1)/(1-t)**2)
Y = sp.cancel(rem.subs(A,0)/(1-t))
assert sp.expand(rem-A*(1-t)**2*X-(1-A)*(1-t)*Y) == 0
for name,B in [('X',X),('Y',Y)]:
    tab = [[int(sp.expand(B).coeff(t,h).coeff(u,i)) for i in range(6)] for h in range(3)]
    assert all(c>=0 for row in tab for c in row)
    print(name,"by t degree, low-to-high u degree:",tab)
assert all(Y.coeff(t,0).expand().coeff(u,i)>0 for i in range(6))
print("The Y term covers k through 7k+a-2; the S term covers 7k through 7k+2a+2.")

terms = [(i,h,e,int(c)) for (i,h,e),c in sp.Poly(u*P,u,A,t).terms()]
def full(a,k):
    n = max(k*i+h*a+e for i,h,e,c in terms)
    z = [0]*(n+1)
    for i,h,e,c in terms:
        z[k*i+h*a+e] += c
    for _ in range(3):
        for d in range(1,len(z)):
            z[d] += z[d-1]
    assert z[-3:]==[0]*3
    z = z[:-3]
    for h in range(2,a+1):
        window = 0
        v = []
        for d in range(len(z)+h-1):
            window += (z[d] if d<len(z) else 0)-(z[d-h] if 0<=d-h<len(z) else 0)
            v.append(window)
        z = v
    return z

# Reverse the u^7 slice at its highest degree 2a+5 before dividing.
assert sp.cancel(-A**2*t**5*r[-1].subs({A:1/A,t:1/t},simultaneous=True)
                 -(1+t)*(1+t-A*t)) == 0
def moment(a,j):
    f = comb(a,2)
    m = Fraction(f,2)+2*a+2-j
    var = Fraction(a*(a-1)*(2*a+5),72)
    x = factorial(a)*(var+m*m+(2*a+2)*m+1-a*a)
    assert x.denominator==1
    return int(x)

for s in (1,2,4,8,16):
    a=3*s-2
    f=comb(a,2)
    cut=f+max(2*a+2,a+4)-3
    k=cut+4
    z=full(a,k)
    assert len(z)-1==7*k+f+2*a+2
    assert z[k]==z[-1]==1 and min(z[k:])==1
    for j in range(-3,a+3):
        assert z[7*k+j]==moment(a,j)
    # At the first excluded degree, the leading u^6 term contributes.
    j=cut-k
    print("s,a,k",s,a,k,"at 7k",z[7*k],"at sharp cutoff: actual minus u^7 alone",
          z[7*k+j]-moment(a,j),flush=True)
```
