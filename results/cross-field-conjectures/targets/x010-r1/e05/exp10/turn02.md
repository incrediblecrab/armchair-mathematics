```python
import itertools as it
import sympy as s

R = s.Rational
rho = R(17,6)
A,D,C,B,G = V = [tuple(R(z,12) for z in p) for p in
                    [(-15,9),(-12,-12),(0,-16),(15,9),(12,12)]]
T,Y = (R(68,55),R(8,11)), (s.Integer(0),R(8,9))
X = [A,D,C,T,Y]
u,v,a,b = s.symbols('u v a b', real=True)
def at(f,x): return s.factor(f.subs({u:x[0],v:x[1]}))
def cross(x,y): return x[0]*y[1]-x[1]*y[0]
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def K(h): return s.expand(rho*(u-h[0])*v-u*(v-h[1]))

# T is both the CB tangency and a root for hub C; Y is the GA axis crossing.
assert cross(sub(B,C),sub(T,C))==0 and 0<T[0]<B[0]
assert cross(sub(B,C),(T[0],rho*T[1]))==0 and at(K(C),T)==0
assert cross(sub(A,G),sub(Y,G))==0 and A[0]<Y[0]<G[0]

# Solve the exact lower certificate after eliminating the mesh LP's relay.
E = [(0,1),(0,2),(1,2),(2,3),(2,4)]
p=s.symbols('p:5')
j=s.symbols('j:5')
def force(i,k):
    return sum(w*(X[i][k]-X[l if i==h else h][k])
               for (h,l),w in zip(E,j) if i in (h,l))
mom=[sum(w*x[k]**2 for x,w in zip(X,p)) for k in range(2)]
eq=[sum(p)-1,mom[0]-mom[1]]+[force(i,k)-p[i]*[1,rho][k]*X[i][k]
                                  for i in range(5) for k in range(2)]
pr=list(s.linsolve(eq,p+j))
assert len(pr)==1 and all(z.is_Rational and z>0 for z in pr[0])
pr=dict(zip(p+j,pr[0]))
assert all(f.subs(pr)==0 for f in eq)
L=mom[0].subs(pr)
print('Index order A,D,C,T,Y; p =',[pr[z] for z in p])
print('Cable order AD,AC,DC,CT,CY; J =',[pr[z] for z in j])
print('A = B =',L,'; deficit from one =',1-L)

# FR-gap is forced to vanish along CB, at C and at Y. Switch to FL
# across CY by adding just one positive hinge anchored at C.
l=v+R(4,3)-R(5,3)*u
m=(1-a)*(v-R(8,9))-R(3,5)*a*u
FRgap=l*m
FLgap=FRgap+b*K(C)
sol=s.solve([at(FLgap,A),at(FLgap,D)],(a,b),dict=True)[0]
aa,bb=sol[a],sol[b]
assert 0<aa<1 and bb>0
rc=s.factor(FRgap.subs(sol))
lc=s.expand(FLgap.subs(sol))
assert L==(1-aa)*R(32,27)
q=aa*u*u+(1-aa)*v*v
rig=s.Poly(rc+L-q,u,v)
assert set(rig.monoms())<= {(1,0),(0,1),(1,1)}
c1,c2,omega=(rig.coeff_monomial(u),rig.coeff_monomial(v)/rho,
             rig.coeff_monomial(u*v)/(rho-1))
assert s.expand(rc+L-q-c1*u-rho*c2*v-(rho-1)*omega*u*v)==0
H=s.hessian(lc,(u,v))
print('Dual: alpha, hinge coefficient, rigid c1,c2,omega =',aa,bb,c1,c2,omega)
print('Right F-L factors:',rc)
print('Left Hessian:',H.tolist(),'determinant:',H.det())
assert H[0,0]>0 and H.det()>0
assert [at(lc,x) for x in [A,D,C,Y]]==[0]*4
assert [at(l,x)>=0 for x in V]==[True]*5
assert all(at(m.subs(sol),x)<=0 for x in [C,B,G,Y])
print('Right second-factor vertex values at C,B,G,Y:',[at(m.subs(sol),x) for x in [C,B,G,Y]])
print('Left polygon ADCY: convex F-L and zero at all four vertices.')
print('Right polygon CBGY: first factor >=0 and second factor <=0.')

# Check both one-sided upper bounds on every side interval in the 150
# two-fixed/two-sliding cases; this includes singular laws and endpoints.
t=s.symbols('t',real=True)
def upper_on_side(x,y):
    xt,yt=(x[k]+t*(y[k]-x[k]) for k in range(2))
    knots={s.Integer(0),s.Integer(1)}
    if y[0]!=x[0]:
        z=-x[0]/(y[0]-x[0])
        if 0<z<1: knots.add(z)
    knots=sorted(knots)
    for t0,t1 in zip(knots,knots[1:]):
        f=lc if xt.subs(t,(t0+t1)/2)<0 else rc
        g=s.Poly(f.subs({u:xt,v:yt}),t)
        candidates=[t0,t1]
        if g.degree()==2 and g.nth(2)<0:
            z=-g.nth(1)/(2*g.nth(2))
            if t0<z<t1: candidates.append(z)
        assert max(g.eval(z) for z in candidates)<=0
    return True
sidechecks=[upper_on_side(x,y) for x,y in zip(V,V[1:]+V[:1])]
ncases=0
for h,k in it.combinations(range(5),2):
    for e,f in it.combinations_with_replacement(range(5),2):
        assert sidechecks[e] and sidechecks[f]
        assert all(at(lc if x[0]<0 else rc,x)<=0 for x in [V[h],V[k]])
        ncases+=1
print('Assignments excluded for all continuous slide parameters:',ncases)
```
