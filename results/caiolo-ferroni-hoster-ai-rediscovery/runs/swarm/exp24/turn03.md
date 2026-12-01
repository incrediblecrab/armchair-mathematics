```python
import sympy as S
from math import comb

m, x, y, p, n, s, a = S.symbols("m x y p n s a")
A = 2*n*(n-1)
B = 3*n*(n-3)
C = (n-3)*(n-4)
D = 2*(n-3)*(n+2)
E = C+D/4
L = m*(p*m+(p-2)*y)/2
P = A*m**2+B*y*m+E*y**2-D/4
T = m*P/12
Y = (1+x)/(1-x)

# Compute (chi^sgn)^m by strict chains of lengths 1,2,3.
def K2(h):
    return (1-x)*(h-1-x)
K3 = -x**3+n*x**2-n*(n-1)*x/2+(n-1)*(n-2)/2
line = m*K2(p)+m*(m-1)/2*p*(1-x)**2
plane = (m*K3 + m*(m-1)/2*(n*(1-x)*K2(n-1)+n*(n-1)/2*(1-x)**3)
         + m*(m-1)*(m-2)/6*n*(n-1)*(1-x)**3)
assert S.cancel(line-(1-x)**2*L.subs(y,Y)) == 0
assert S.cancel(plane-(1-x)**3*T.subs(y,Y)) == 0
print("Normalized incidence powers for all sizes:",S.factor(L),S.collect(T,m))

# For |y|<=1, P has real roots, its vertex lies in (-1,1),
# and its endpoint values are positive (including n=3).
end_disc = n*(n-3)*(n**2+13*n-32)
assert S.expand(S.discriminant(P,m)-((1-y**2)*A*D+y**2*end_disc)) == 0
assert S.expand(2*A-B-n*(n+5)) == 0
assert S.expand(E-3*(n-3)*(n-2)/2) == 0
for h in (-1,1):
    w = 1+h*y
    assert S.expand(P.subs(m,h) - (12+6*(n-3)*w+E*w**2)) == 0
print("Plane root bounds certified symbolically; endpoint floor 12; 2A-B =", S.factor(2*A-B))

# Independent diagonal reconstruction via the numerator of the power series:
# N_y(s)=(1-s)^(r+1) sum_{m>=1} q_y(m) s^(m-1).
# Degree <=r-1 since q_y(0)=0. Recover coefficients by finite differences.
def diagonal(k,pp,nn):
    r = 5+2*k
    q = L.subs(p,pp)*T.subs(n,nn)*L.subs(p,3)**k
    vals = [S.Poly(q.subs(m,j),y) for j in range(1,r+1)]
    H = S.Poly(0,x)
    for i in range(r):
        c = sum(((-1)**j*comb(r+1,j)*vals[i-j] for j in range(i+1)),S.Poly(0,y))
        H += S.Poly(S.cancel(x**i*c.as_expr().subs(y,Y)*(1-x)**r),x)
    H = H.exquo(S.Poly((1-x)**r,x))
    assert H.degree()==r-1 and H.all_coeffs()==H.all_coeffs()[::-1]
    return H

for k,pp,nn in ((2,28,8),(3,2,3),(5,153,18)):
    H = diagonal(k,pp,nn)
    if k==2:
        g = [2268,441532,6481774,13654654,2404584]
        assert H == S.Poly(sum(c*x**i*(1+x)**(8-2*i) for i,c in enumerate(g)),x)
    Q = H.sqf_part()
    print("k,p,n", (k,pp,nn), "degree, square-free degree, negative root count:",
          H.degree(),Q.degree(),Q.count_roots(-S.oo,0),flush=True)
```
