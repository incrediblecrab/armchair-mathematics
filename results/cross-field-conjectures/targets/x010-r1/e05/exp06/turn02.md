```python
import sympy as s
from itertools import combinations
Q = s.Rational
F = s.factor
A0, B0 = Q(5,2), Q(45,4)
y,H = s.symbols('y H', real=True)
b = 6*y-9
r = 4*y*H/(3*H+b)
mc = (b+5)/(20*y)
my = (3*H-5)/(3*y*(H-b))
mr = (5-3*b)/(3*r*(H-b))
D = F(A0*(mc+my+mr)-my*y**2-mr*r**2)
G = F(25*mc+my*b**2+mr*H**2-B0*(mc+my+mr))
h = (8+2*s.sqrt(7))/3
R = s.radsimp(s.cancel(G.subs(y,1)/D.subs(y,1)).subs(H,h)).expand()
C = A0*R+B0
print("flank slope at y=1:",F((G/D).subs(y,1)),"; cap height:",h,"; exact candidate R:",R)
print("anchor and cap designs (y=1; per-flank masses and cables; centre to neighbour, neighbour to leaf)")
for z in (3,h):
    print(z, [s.simplify(w.subs({y:1,H:z})) for w in (r,mc,my,mr,1/y,mr*r/(r-y),D,G)])

# A discrete dual: on each flank use a single rigid motion with reflected rotation.
V = [(s.Integer(k),s.Integer(2*k*k-5)) for k in range(-2,3)]+[(s.Integer(2),Q(9,2)),(s.Integer(-2),Q(7,2))]
t = s.symbols('t',real=True)
S = set(V)
for (u0,v0),(u1,v1) in zip(V,V[1:]+V[:1]):
    du,dv=u1-u0,v1-v0
    u,v=u0+t*du,v0+t*dv
    for f in [u,v,dv*u-4*du*v]+[3*u*v-4*i*v+j*u for i,j in V]:
        p=s.Poly(f,t)
        if p.degree() in (1,2):
            for z in p.real_roots():
                if z>=0 and z<=1:
                    S.add((s.expand(u.subs(t,z)),s.expand(v.subs(t,z))))
S=sorted(S,key=lambda x:tuple(map(float,x)))
cy=(11-2*R)/16
a=Q(9,4)
def U(x):
    u,v=x
    if u==0:
        return (0,cy)
    return (s.sign(u)*(Q(3,2)+a*(v+3)),cy-Q(3,4)-a*(abs(u)-1))
def gap(x):
    u,v=x
    f,g=U(x)
    return s.expand(C-R*u*u-v*v-u*f-4*v*g)
def work(x,z):
    return s.expand(sum((c-d)*(f-g) for c,d,f,g in zip(x,z,U(x),U(z))))
def sign(z):
    z=s.expand(z)
    if z==0: return 0
    if z.is_positive: return 1
    if z.is_negative: return -1
    return int(s.sign(s.polys.numberfields.to_number_field(z).to_root()))
gaps=[gap(x) for x in S]
print("dual mass gaps exact",[(i,z) for i,z in enumerate(gaps)])
print("mass gap signs",[sign(z) for z in gaps])
ws=[sign(work(x,z)) for x,z in combinations(S,2)]
print("pair signs histogram",{k:ws.count(k) for k in set(ws)})

# Exact positivity on two boxes. Leaf containment implies 3<=H<=9/2;
# the right cap gives y >= 3*(H-4)*(H-3)/(24-5*H), also necessary on the left.
# Clear positive denominators and use coefficient signs after mapping to the positive orthant.
P=s.Poly(s.cancel((R*D-G)*72*H*y*(H+2*y-3)),y,H,extension=s.sqrt(7)).as_expr()
z,w=s.symbols('z w', real=True)
def box_coeffs(lo,hi,Ynum,Yden):
    py=s.Poly(P,y)
    dy=py.degree()
    # y=(Ynum/Yden+5*z/4)/(1+z)
    pol=s.Poly(0,z,H,extension=s.sqrt(7))
    for (i,),coef in py.terms():
        pol+=s.Poly(coef,z,H,extension=s.sqrt(7))*s.Poly(Ynum+Q(5,4)*Yden*z,z,H,extension=s.sqrt(7))**i*s.Poly(Yden*(1+z),z,H,extension=s.sqrt(7))**(dy-i)
    dh=pol.degree(H)
    out=s.Poly(0,z,w,extension=s.sqrt(7))
    for (i,j),coef in pol.terms():
        out+=s.Poly(coef*z**i,z,w,extension=s.sqrt(7))*s.Poly(lo+hi*w,z,w,extension=s.sqrt(7))**j*s.Poly(1+w,z,w,extension=s.sqrt(7))**(dh-j)
    neg=[(ij,c) for ij,c in out.terms() if sign(c)<0]
    print("box",lo,hi,"degrees",dy,dh,"nonzero coefficient count",len(out.terms()),"negative coefficients",neg)
box_coeffs(3,h,1,1)
box_coeffs(h,Q(9,2),3*(H-4)*(H-3),24-5*H)
```
