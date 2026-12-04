```python
import sympy as S
x, Z, e = S.symbols("x Z e", real=True)
d = S.symbols("d", positive=True)
q, b = S.symbols("q b", real=True)

# Test the whole affine-background, single axial harmonic family, INCLUDING
# a varying phase (hence a tilted Hessian). Normalize 2s0=1, M-b=1.
# L=b*(1+2*x)+Re(G(x)*exp(i*kappa*z)), G(0)=1, G'(0)=-2*b+i*q.
# G''=-(d+q^2)G/(1+2*x). Use Z=kappa*z+q*x to diagonalize Hess(M-L).
# Resonance forces d*kappa^2=k^2*(d+q^2+kappa^2), so d>k^2>=1.
I = S.I
g = [S.Integer(1), -2*b+I*q]
for j in range(3):
    prev = 2*j*(j+1)*g[j+1]
    g.append(S.expand((-prev-(d+q*q)*g[j])/((j+2)*(j+1))))

def component(m):
    return S.expand(-sum(S.re(g[j]*I**(m-j)) * x**j*(Z-q*x)**(m-j) /
                         S.factorial(m-j) for j in range(m+1)))

assert S.expand(component(2)-(d*x*x+Z*Z)/2)==0
p3,p4=component(3),component(4)

def mean(f):
    v=S.Integer(0)
    for (i,j),a in S.Poly(f,x,Z).terms():
        if i%2==0 and j%2==0:
            n=(i+j)//2
            v+=a*S.factorial(i)*S.factorial(j)/(2**n*d**(i//2)*
                S.factorial(i//2)*S.factorial(j//2)*S.factorial(n))
    return S.factor(v)

period=mean(3*p3**2-2*p4)
weight=S.factor((1+b)*mean(4*x*x+4*x*p3)-1)
print("period residual:",period)
print("weighted residual (times M):",weight)
v=S.symbols("v", nonnegative=True)
P=S.Poly(S.fraction(period)[0].subs(q**2,v),b)
W=S.Poly(S.fraction(weight)[0].subs(q**2,v),b)
print("period discriminant in b:", S.factor(P.discriminant()))
print("resultant in b:",S.factor(S.resultant(P.as_expr(), W.as_expr(), b)))
for vv in [0,1,4]:
    dd=S.symbols("D", positive=True)
    res=S.factor(S.resultant(P.as_expr(),W.as_expr(),b).subs({v:vv,d:1+dd}))
    print("q^2 =",vv,"positive roots for d-1:",
          [(i,m) for i,m in S.polys.polytools.intervals(res,eps=S.Rational(1,1000)) if i[1]>0])
```
