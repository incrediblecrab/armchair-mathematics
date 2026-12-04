```python
import sympy as S

x, y, z, u, t, s, b = S.symbols("x y z u t s b")
R = 1-u**2
h = 2+3*u-u**3
L = S.cancel(S.diff(h,u)/R)
K = R+2*u*S.diff(R,u)+x*L
at = lambda p: p.subs(u,x*z)
p = z*at(R)**2+at(h)
F = x**2*y+p
D = [S.diff(F,v) for v in (x,y,z)]
d = (z-2)*(1-3*x)
for q in (p.subs(z,d)-z, d.subs(z,p)-z):
    assert S.rem(q, x**2, x) == 0
print("Two-sided inverse modulo x² certified: F is a coordinate.")

# On an asymptotically critical sequence, x²=F_y -> 0,
# y*x² -> 0 and z*F_z -> 0. Also u=xz stays bounded:
# F_z is a polynomial in u with constant nonzero leading coefficient
# and remaining coefficients bounded as x -> 0.
assert S.expand(D[2]-at(R*K)) == 0
assert S.Poly(R*K,u).LC() == 5
B = F-y*D[1]-at(h)
assert S.expand(x*B-at(u*R**2)) == 0
assert S.expand(at(K)*B-at(R)*z*D[2]) == 0

# These identities specialize at infinity in the bounded variables u,t.
K0 = K.subs(x,0)
gb = S.groebner([u*R**2, R*K0, K0*(t-h)], u,t,order="lex")
print("Necessary boundary equations:", list(gb))
assert gb.reduce(t*(t-4))[1] == 0

def arc(alpha, xval, uval, scale):
    zval = uval/xval
    # Cancel F_x exactly; for uval=alpha this gives y=0.
    yval = -(2*zval**2*R*S.diff(R,u)+zval*R*L).subs(u,uval)/(2*xval)
    pt = [xval,yval,zval]
    sub = dict(zip((x,y,z),pt))
    c = h.subs(u,alpha)
    data = [scale]+[scale*v for v in pt]+[F.subs(sub)-c]
    data += [v*q.subs(sub) for v in pt for q in D]
    data = [S.cancel(v) for v in data]
    assert all(S.denom(v).subs(s,0) != 0 for v in data)
    end = [S.factor(v.subs(s,0)) for v in data]
    assert end[4:] == [0]*10
    return end[:4]

for alpha in (-1,1):
    c = h.subs(u,alpha)
    assert S.cancel(F.subs({x:s,y:0,z:alpha/s})-c) == 0
    print("t =", c, "directions:", arc(alpha,s,alpha+b*s**2,s),
          "and", arc(alpha,s**3,alpha+s**5,s**4))
print("Since x -> 0, W=X=0 at infinity. The arcs fill this entire line at")
print("each of t=0,4 and the elimination excludes every other t above a=0.")
```
