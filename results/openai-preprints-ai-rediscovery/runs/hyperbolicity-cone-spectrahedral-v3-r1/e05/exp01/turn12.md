```python
# Add range directions invisible to the curvature. Their first contribution is
# a positive inverse-pencil square at order four. Test whether they repair the
# 13-dimensional model simultaneously at both pair-contraction poles.
import itertools as it
import sympy as s

a,b,S,u,v = s.symbols('a b S u v')
z = s.Matrix([(S+u)/2,(S-u)/2,(-S+v)/2,(-S-v)/2])
d = [s.Matrix(col) for col in [(1,0,1),(-1,0,1),(0,1,-1),(0,1,1)]]
def B(f):
    return sum((x*di*di.T for x,di in zip(f,d)),s.zeros(3))
def W(z):
    h = z[0]+z[1]
    return s.Matrix([[h,0,0,0],[0,h,0,0],[0,0,z[0]-z[1],z[2]-z[3]]])
def lift(J,q):
    # Each tuple is (positive weight, vector E(z)q for a hidden B-copy).
    e = s.eye(3)
    squares = [(s.Rational(1,16),e[:,2]*S*(q[0]-q[5]))]
    for i in [0,1]:
        squares += [(s.Rational(5,16),e[:,i]*S*q[j]) for j in [10,11]]
        squares += [(s.Rational(3,4),e[:,i]*u*q[11])]
    return sum(k*(h.T*J*h)[0] for k,h in squares)

assert B((a,a,b,b)) == s.diag(2*a,2*b,2*(a+b))
J = B((a,a,b,b)).inv()
w = W(z).reshape(12,1)
q = s.kronecker_product(J,s.eye(4))*w
r = (q.T*w)[0]
# Common change to the four off-H top blocks, invisible through order three.
mean = s.zeros(12)
mean[0,5] = mean[5,0] = s.Rational(1,32)
fix = lift(J,q)-r*(q.T*mean*q)[0]
target = (-S**4+S**2*(u**2+v**2)+3*u**2*v**2)/(32*a*b*(a+b))
assert s.cancel(fix-target)==0
print("Exact fourth contact for every a,b>0 and every S,u,v; seven hidden B-copies.")

# A common +I in the visible top makes all four axis Schur blocks strictly
# positive (the canonical wedge blocks were PSD). Cancel its quartic effect
# by 48 additional hidden B-copies. A sufficiently large common positive
# shift of the hidden top then makes every off-H coefficient positive
# definite, without affecting fourth contact.
assert (s.eye(12)+mean).is_positive_definite
passive = sum((W(z)[:,l].T*J*W(z)[:,l])[0]*q[k]**2
              for l in range(4) for k in range(12))
assert s.cancel(passive-r*(q.T*q)[0])==0
print("PSD-axis completion size:",13+3*(7+48))

# Check the actual quartic jet off the pair-symmetric slice.
wp = list(it.combinations(range(4),2))
pairs = [(0,1),(2,3),(4,5),(6,7)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in wp if (i,j)!=(2,3)}
bases = [I for I in it.combinations(range(8),4) if frozenset(I) not in bad]
C = []
for j in range(4):
    wj = W(s.eye(4)[:,j]-s.ones(4,1)/4)
    V = wj.reshape(12,1)
    D = s.Matrix(6,12,lambda k,h:
        wj[h//4,wp[k][0]]*int(h%4==wp[k][1])-wj[h//4,wp[k][1]]*int(h%4==wp[k][0]))
    C.append(V*V.T+D.T*D)
def gap(f,suv):
    sub = dict(zip((S,u,v),suv))
    zz = z.subs(sub)
    J = B(f).inv()
    J4 = s.kronecker_product(J,s.eye(4))
    ww = W(zz).reshape(12,1)
    q = J4*ww
    r = (q.T*ww)[0]
    Cz = sum((x*M for x,M in zip(zz,C)),s.zeros(12))
    h = -(q.T*Cz*q)[0]
    kL = ((Cz*q).T*J4*(Cz*q))[0]-r*(q.T*(sum(C,s.zeros(12))/4+mean)*q)[0]
    kL += lift(J,q).subs(sub)
    t,Y = s.symbols('t Y')
    x = list(f)+[t*zi+Y/4 for zi in zz]
    p = s.Poly(sum(s.prod(x[i] for i in I) for I in bases),t,Y)
    c = lambda i,j:p.coeff_monomial((i,j))
    assert c(0,1)*r + c(2,0) == 0
    assert c(0,1)*h + c(3,0) + c(1,1)*r == 0
    return -(c(4,0)+c(2,1)*r+c(0,2)*r**2+c(1,1)*h)/c(0,1)-kL
for f in [(1,1,3,3),(1,2,3,3),(1,2,3,4)]:
    print("f =",f,"remaining polynomial-minus-pencil gaps:",
          [gap(f,suv) for suv in [(2,0,0),(0,2,2),(1,1,1),(1,2,-3)]])
```
