```python
from math import comb
import sympy as S

# Extract compact integer certificates for the all-a exclusion.
# Strengthen the target by 9: this would give 2V <= -9 and hence V <= -5.
x,y,z = S.symbols("x y z")
f = lambda t:t*(t-1)*(t-2)
c = lambda t:2*t**3-5
R = lambda t:c(t)/f(t)
G = lambda a:f(a-1)+6
cap = lambda a:2*a**3+34

def cert(label,expr):
    p,q = S.fraction(S.cancel(expr))
    p = S.Poly(p,x,y)
    q = S.Poly(q,x,y)
    assert min(q.coeffs())>=0 and q.eval({x:0,y:0})>0
    assert min(p.coeffs())>=0
    print(label,": denominator",S.factor(q.as_expr()),"; numerator by powers of y",
          [S.expand(p.as_expr()).coeff(y,i) for i in range(p.degree(y)+1)])

cert("ratio derivative",(-S.diff(R(z),z)).subs(z,x+3))
a=x+6
cert("m<=a/2",G(a)*R(a/2)-cap(a))
m=x+4
a=2*m-1
cert("m=(a+1)/2",4*c(m)+(G(a)-4*f(m))*R(m-1)-cap(a))

def unique(u,j):
    m=u+1+j
    a=2*u+j
    return c(m)+(G(a)-f(m))*R(u)-cap(a)

cert("unique maximum, j>=1",unique(x+3,y+1))
cert("unique maximum, j=0 and u>=10",unique(x+10,0))

for u in range(3,10):
    a=2*u
    m=u+1
    need=comb(a-1,3)+1-comb(m,3)
    dp=[0]
    for k in range(1,need+1):
        dp.append(min(c(t)+dp[max(0,k-comb(t,3))] for t in range(3,u+1)))
    print("exception a",a,"remaining score",need,"minimum total adjusted cost",
          c(m)+dp[-1],"excess over 2a^3+34",c(m)+dp[-1]-cap(a))
    assert c(m)+dp[-1]>=cap(a)
```

