```python
import sympy as S
from math import comb

m,v,y,x,p,n,a,b,w = S.symbols("m v y x p n a b w")
f,df = S.symbols("f df")
s = (v-1)/(v+1)

# E(q)(v)=(1-s)^2 sum_{m>=1} q(m)s^(m-1). Check the operator
# E((m-a)q) by applying s*d/ds+1-a before the change of variables.
operator = (1-s)**2*((1-a)*f/(1-s)**2 +
    s/S.diff(s,v)*(df/(1-s)**2 + f*S.diff(1/(1-s)**2,v)))
assert S.cancel(operator-((v-a)*f+(v**2-1)*df/2)) == 0
print("compact Euler operator: (v-a)f + (v^2-1)f'/2; E(m)=1")

A = 2*n*(n-1)
B = 3*n*(n-3)
C = 3*(n-3)*(n-2)/2
D = (n-3)*(n+2)/2
P = A*m*m+B*y*m+C*y*y-D
disc1 = n*(n-3)*(n*n+13*n-32)
assert S.expand(S.discriminant(P,m)-(4*A*D*(1-y*y)+disc1*y*y)) == 0
print("plane discriminant at |y|=1, n=b+3:", S.factor(disc1.subs(n,b+3)))
for e in [-1,1]:
    assert S.expand(P.subs({m:e,y:e*(w-1),n:3+b})
                    -(12+6*b*w+3*b*(b+1)*w*w/2)) == 0
assert S.expand(2*A-B-n*(n+5))==0
print("endpoint P(+-1)=12+6*b*w+3*b*(b+1)*w^2/2, w=1+-y")

def L(h):
    return m*(h*m+(h-2)*y)/2

def compact_diagonal(k,pp,nn):
    r = 2*k+5
    q = S.Poly(L(pp)*m*P.subs(n,nn)*L(3)**k/12,m)
    out = S.Poly(0,v,domain=S.QQ)
    ej = S.Poly(1,v,domain=S.QQ)
    V = S.Poly(v,v,domain=S.QQ)
    for j in range(1,r+1):
        cj = S.Poly(q.nth(j).subs(y,v),v,domain=S.QQ)
        out += cj*ej
        ej = V*ej+(V**2-1)*ej.diff()/2 if False else (
            V*ej+((V**2-1)*ej.diff()).mul_ground(S.Rational(1,2)))
    assert out.degree()==r-1 and out == S.Poly(out.as_expr().subs(v,-v),v)
    H = sum((out.nth(j)*S.Poly((1+x)**j,x)*S.Poly((1-x)**(r-1-j),x)
             for j in range(r)),S.Poly(0,x)).to_exact()
    assert H.nth(0)==(pp-1)*comb(nn-1,2)*2**k
    assert H.degree()==r-1
    return out,H

for k,pp,nn in ((2,28,8),(3,2,3),(7,45,10)):
    Q,H = compact_diagonal(k,pp,nn)
    assert Q.sqf_part().count_roots(-1,1)==2*k+4
    if k==2:
        print("balanced (2,28,8) H ascending:",list(reversed(H.all_coeffs())))
    print("k,p,n",(k,pp,nn),"compact diagonal distinct roots in (-1,1):",Q.degree())
```
