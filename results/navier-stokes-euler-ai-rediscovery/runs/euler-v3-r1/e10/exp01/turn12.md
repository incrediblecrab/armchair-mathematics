```python
# Certify a specific C-infinity meridional actuator, rather than assuming
# that unspecified smoothing preserves the three nonzero cubic responses.
import sympy as s
r, m = s.symbols('r m')
seed = s.Poly(r**13*(r-1)**6*(2-r)**6, r)
f = s.Poly.from_dict({(n,): c*(n+1)*(n-8)*(n-12) for (n,),c in seed.terms()}, r)
h = (2*f+s.Poly(r,r)*f.diff())*s.Rational(1,6)
assert all(p.eval(a)==0 for p in (f,f.diff(),f.diff().diff(),h,h.diff()) for a in (1,2))
N = max(sum(abs(c)*2**n*n**j for (n,),c in p.terms()) for p in (f,h) for j in (0,1,2))

# At fixed angle set G = r*Du in the orthonormal spherical frame, D=r*d/dr.
# Nonzero entries are Df*P2, -3*mu*sin(theta)*(f-h), -3*mu*sin(theta)*Dh,
# f*P2+3*(1-2*mu**2)*h, f*P2-3*mu**2*h. Consequently B=20*N bounds
# |u|, |Du_radial_log|=|D u|, ||G|| and ||D G|| (piecewise for D G).
B = 20*N
H = 0
for l in (2,4,6):
    k = -l-1
    poly = s.Poly(s.legendre(l,m),m)
    v,v1,v2 = [sum(abs(c) for _,c in p.terms()) for p in
               (poly,poly.diff(),poly.diff().diff())]
    H = max(H,(abs(k*(k-1))+2*abs(k))*v+(2*abs(k-1)+2)*v1+v2)
# H bounds ||Hess(r^(-l-1)P_l)|| on r>=1 for all three tests.

# Average u(x/lambda) against any smooth unit-mass nonnegative density
# compactly supported in (1,1+eta). This is smooth convolution in log r.
# The three zero Mellin moments stay zero since each dilate multiplies its
# moment of weight r^a by lambda^(a+1). The averaged field has support
# 1<=r<3. Both |delta u| and ||delta Du|| are <= B*eta: for the latter,
# compare G at r/lambda and r, then divide by r. No derivative of the
# density enters. With dx/(4*pi) this support has volume <=9.
# For w=-Leray((u.grad)u), ||w||_2<=3B^2 and ||delta w||_2<=6B^2*eta.
# The change in 2*integral Hess[u,w] is therefore <=54 H B^3 eta.
eta = s.Rational(1,2)**512
err = 54*H*B**3*eta
def ceil_log2(q):
    n = int(s.numer(q)).bit_length()-int(s.denom(q)).bit_length()
    return n + int(q > s.Integer(2)**n)
print("B <= 2^",ceil_log2(B),"; H <=",H)
print("absolute error in EVERY cubic response <= 2^",ceil_log2(err))
assert err < 1
rows = (s.Rational(38309805613740350696704908404977476,17194402941011477413461229),
       -s.Rational(424436736824881920361298451473837568,3529696096693553285932357925),
       -s.Rational(187463547481252007848147866980808192,262205995754378244097832303))
print("open integer enclosures for smooth responses:",
      [(s.floor(a-err),s.ceiling(a+err)) for a in rows])
assert all(abs(a)>err for a in rows)
assert all(R*2*(1+eta)<T for R,T in [(3,9),(9,27),(27,64)])
```
