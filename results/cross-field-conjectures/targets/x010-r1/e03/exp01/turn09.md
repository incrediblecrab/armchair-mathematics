```python
import sympy as s

# Test every joint enlargement at once for an asymmetric triangle family.
# Normalize the apex to H=(0,1); the base is v=-T and the slants are
# u=-a(1-v), u=b(1-v). Neither a=b nor a special rate is required.
a,b,T,r=s.symbols("a b T r", positive=True)
z,t=s.symbols("z t", real=True)
g=r/(r-1)
H=s.Matrix([0,1])
Lam=s.diag(1,r)
def R(x): return s.Matrix([-x[1],x[0]])
def zero(x):
    for e in (list(x) if isinstance(x,s.MatrixBase) else [x]):
        assert s.factor(e)==0, s.factor(e)
def point(z,t): return s.Matrix([z*t,1-t])
x=point(z,t)
K=(Lam*x).dot(R(x-H))
zero(K-z*t*(r-(r-1)*t))

# U(x)=constant + h(z) R(x-H) is monotone for every nondecreasing h:
# pair work factors, even on a ray containing multiple sites. At H it is zero.
Z,L,h,k=s.symbols("Z L h k",real=True)
y=point(Z,L)
zero((h*R(x-H)-k*R(y-H)).dot(x-y)-t*L*(z-Z)*(h-k))
zero(R(x-H).dot(x-H))

# Dictionary designs: apex and the two slant sites at the same height -d.
# Leaf equilibrium holds at rc=1+1/d. At lower rates, interpolate with reset.
d=s.symbols("d",positive=True)
rc=1+1/d
X=[point(-a,1+d),point(b,1+d),H]
p=[b/((a+b)*(1+d)),a/((a+b)*(1+d)),d/(1+d)]
zero(sum(p)-1)
zero(sum((pi*xi for pi,xi in zip(p,X)),s.zeros(2,1)))
edges={(0,2):p[0],(1,2):p[1]}
theta=(r-1)/(rc-1)
for i in range(3):
    force=s.zeros(2,1)
    for j in range(3):
        if i!=j:
            J=theta*edges.get(tuple(sorted((i,j))),0)+(1-theta)*p[i]*p[j]
            force+=J*(X[i]-X[j])
    zero(force-p[i]*Lam*X[i])
mom=[s.factor(sum(pi*xi[k]**2 for pi,xi in zip(p,X))) for k in (0,1)]
zero(mom[0]-a*b*(1+d)); zero(mom[1]-d)
for xi in X[:2]:
    zero((s.diag(1,rc)*xi).dot(R(xi-H)))
print("Normalized triangle vertices:",[(-a*(1+T),-T),(b*(1+T),-T),(0,1)])
print("Verified 3-site moments:",mom,"at r <= 1+1/d")
print("d=min(T,1/(r-1)): the two lower sites are base vertices or vertex-generated leaf roots.")

# Vertical axis pair and pointwise static inequalities.
axis=[s.Matrix([0,-T]),H]; mass=[1/(1+T),T/(1+T)]
J=r*mass[0]*mass[1]
for i in (0,1): zero(J*(axis[i]-axis[1-i])-mass[i]*Lam*axis[i])
zero(sum(pi*xi[1]**2 for pi,xi in zip(mass,axis))-T)
u,v=x
zero((1-v)*(T+v)-(T+(1-T)*v-v*v))
zero((u+a*(1-v))*(b*(1-v)-u)
     -(a*b*(1-v)**2+(b-a)*u*(1-v)-u*u))
print("Low-rate bounds (Eu=Ev=Euv=0): B<=T, A<=ab(1+B).")
print("Both maxima attained together at d=T when T(r-1)<=1.")

# T(r-1)>=1: the candidate frontier joins (0,T) to (ab*g,g-1).
# Check global duals, symbolically over the full triangle 0<=t<=1+T,
# -a<=z<=b, not just at dictionary or mesh sites.
Astar=a*b*g
def excess(w1,w2,C,hz):
    c1=g*w1*(a-b)
    c2=(C-w2)/r
    U=s.Matrix([c1,c2])+hz*R(x-H)
    return w1*u*u+w2*v*v+(Lam*x).dot(U)-C

FA=excess(1,0,Astar,z/(r-1))
zero(FA-t*g*(z+a)*(z-b))
print("High-rate horizontal excess F-C = t*g*(z+a)*(z-b) <= 0, g=r/(r-1).")

w=(T-(g-1))/Astar
zero(w*Astar+(g-1)-T)
for side,step,Bend in [
    ("left",-1/((r-1)*a),g*w*z*(z+a)),
    ("right",1/((r-1)*b),g*w*z*(z-b))
]:
    hz=w*z/(r-1)+step
    FB=s.cancel(excess(w,1,T,hz)/t)
    slope=(1+z/a) if side=="left" else (1-z/b)
    zero(FB-(Bend-(1+T-t)*slope))
    print(side,"(F-T)/t = g*w*z*(z% s) - (1+T-t)*%s" %
          ("+a" if side=="left" else "-b",str(slope)))
    zero(s.diff(hz,z)-w/(r-1))
zero((1/((r-1)*b)+1/((r-1)*a))-(a+b)/((r-1)*a*b))
print("Both slopes are nonnegative on their half intervals; h has an upward jump at z=0.")
print("Exact upper frontier: A<=ab*g, w*A+B<=T, w=(T-g+1)/(ab*g); both endpoints are dictionary designs.")
print("No combination of side or interior sites improves any upper normal in this family.")
```
