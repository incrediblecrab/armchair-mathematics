```python
from math import isqrt
from fractions import Fraction
import sympy as s
import numpy as np

# All certificate arithmetic is in Q(sqrt(2041),sqrt(1321)), with the
# positive embeddings. Floating point is used only to select two hinges.
a, b = s.sqrt(2041), s.sqrt(1321)
K = s.QQ.algebraic_field(a, b)
assert K.ext.as_expr() == a+b
def q(i,j=1): return K.convert(s.Rational(i,j))
z,one=q(0),q(1)
def sign(x):
    if not x: return 0
    coeff=[Fraction(str(y)) for y in x.to_list()]
    D=10**12
    while True:
        t=isqrt(2041*D*D)+isqrt(1321*D*D)
        lo,hi=Fraction(t,D),Fraction(t+2,D)
        l=h=Fraction(0)
        for c in coeff:
            v=(l*lo,l*hi,h*lo,h*hi)
            l,h=min(v)+c,max(v)+c
        if l>0: return 1
        if h<0: return -1
        D*=D
def fl(x): return float(K.to_sympy(x).evalf(25))
def solve(rows,rhs):
    n=len(rhs)
    T=[list(r)+[v] for r,v in zip(rows,rhs)]
    for j in range(n):
        k=next(k for k in range(j,n) if T[k][j])
        T[j],T[k]=T[k],T[j]
        d=T[j][j]
        T[j]=[x/d for x in T[j]]
        for k in range(n):
            if k!=j and T[k][j]:
                d=T[k][j]
                T[k]=[x-d*y for x,y in zip(T[k],T[j])]
    return [r[-1] for r in T]

k=q(5,11)
H,D,R=(q(-1),one),(q(1,4),q(-31,16)),(one,one)
L=((K.from_sympy(a)-q(149))/q(90),(-q(61)-K.from_sympy(a))/q(120))
M=(q(64,209),one)
N=((q(211)-K.from_sympy(b))/q(150),(-q(59)-K.from_sympy(b))/q(120))
def leaf(h,x):
    u,v=x
    return q(15)*u*v-q(16)*h[0]*v+h[1]*u
assert not any(leaf(h,x) for h,x in [(H,L),(D,M),(R,N)])
X=[H,L,D,M,R,N]
assert L[1]==-(q(7)+q(3)*L[0])/q(4) and N[1]==-(q(9)-q(5)*N[0])/q(4)
shifts=[q(16)*(x[0]-h[0]) for h,x in [(H,L),(D,M),(R,N)]]
assert all(sign(q(16)-v)>=0 and sign(v+q(16))>=0 for v in shifts)

def raw(e,g):
    f=[e*(H[j]-D[j]) for j in range(2)]
    t=[g*(R[j]-D[j]) for j in range(2)]
    p=[]
    for h,x,y in [(H,L,f),(D,M,[-f[j]-t[j] for j in range(2)]),(R,N,t)]:
        p+=solve([[h[0],x[0]],[h[1],x[1]]],[y[0],y[1]/q(16)])
    return p
def mom(p,d): return sum((m*x[d]**2 for m,x in zip(p,X)),z)
p1,p2=raw(one,z),raw(z,one)
e,g=solve([[sum(p1,z),sum(p2,z)],[mom(p1,0)-k*mom(p1,1),mom(p2,0)-k*mom(p2,1)]],[one,z])
p=raw(e,g)
J={(0,2):e,(2,4):g}
for i in [0,2,4]:
    J[i,i+1]=q(16)*p[i+1]*X[i+1][1]/(X[i+1][1]-X[i][1])
assert all(sign(x)>0 for x in p+list(J.values()))
for i,x in enumerate(X):
    for d,rate in enumerate([one,q(16)]):
        assert sum((w*(x[d]-X[j if i==h else h][d]) for (h,j),w in J.items() if i in (h,j)),z)==rate*x[d]*p[i]
C=mom(p,0)
assert sum(p,z)==one and C==k*mom(p,1)
assert sign(C-q(66419370,10**8))>0 and sign(q(66419371,10**8)-C)>0
print("exact primal: shifts",list(map(fl,shifts)),"C in (0.66419370,0.66419371); balance checked")

# Right middle cell uses the rigid field c+omega*Rx; the left middle
# cell adds beta*R(x-D). Solve its six saturation conditions exactly.
rows=[]; rhs=[]
for x,left in [(H,1),(L,1),(D,0),(M,0),(R,0),(N,0)]:
    u,v=x
    rows.append([u*u-k*v*v,u,q(16)*v,q(15)*u*v,leaf(D,x) if left else z,-one])
    rhs.append(-k*v*v)
alpha,c1,c2,omega,beta,Cd=solve(rows,rhs)
assert C==Cd and sign(alpha)>0 and sign(one-alpha)>0 and sign(beta)>0
print("dual alpha,c1,c2,omega,beta,C",list(map(fl,[alpha,c1,c2,omega,beta,C])))
def gap(x,left,h=None,weight=z):
    u,v=x
    F=alpha*u*u+(one-alpha)*k*v*v+c1*u+q(16)*c2*v+q(15)*omega*u*v
    if left: F+=beta*leaf(D,x)
    if h is not None: F+=weight*leaf(h,x)
    return C-F
def edgequad(x,y,func):
    mid=tuple((u+v)/q(2) for u,v in zip(x,y))
    f0,f1,fm=func(x),func(y),func(mid)
    a2=q(2)*(f0+f1-q(2)*fm)
    return f0,f1-f0-a2,a2
def edges(cell):
    return zip(cell,cell[1:]+cell[:1])
def good(Q):
    c,b,a=Q
    if sign(c)<0 or sign(c+b+a)<0: return False
    if sign(a)>0 and sign(b)<0 and sign(b+q(2)*a)>0:
        return sign(q(4)*a*c-b*b)>=0
    return True
def minfloat(Q):
    c,b,a=Q
    v=min(c,c+b+a)
    if a>0 and b<0<b+2*a: v=min(v,c-b*b/(4*a))
    return v

innerL=[H,L,D,M]; innerR=[D,N,R,M]
outerL=[H,(q(-5,4),z),(q(-5,4),q(-13,16)),L]
outerR=[N,(q(5,4),q(-11,16)),(q(5,4),z),R]
for cell,left in [(innerL,True),(innerR,False)]:
    test=[good(edgequad(x,y,lambda w:gap(w,left))) for x,y in edges(cell)]
    print("middle cell exact edge tests",test)
for name,cell,left,h,orient in [("outer left",outerL,True,H,-one),("outer right",outerR,False,R,one)]:
    base=[]; slope=[]
    for x,y in edges(cell):
        base.append(edgequad(x,y,lambda w:gap(w,left)))
        slope.append(edgequad(x,y,lambda w:-orient*leaf(h,w)))
    v0=np.array([[fl(v) for v in row] for row in base])
    v1=np.array([[fl(v) for v in row] for row in slope])
    found=False
    for den in [1,2,4,8,16,32,64,100,256,1024]:
        for num in range(0,3*den+1):
            if min(minfloat(t) for t in (v0+(num/den)*v1)) < -1e-11: continue
            w=q(num,den)
            tests=[good(tuple(m+w*n for m,n in zip(r,t))) for r,t in zip(base,slope)]
            if all(tests):
                print(name,"exact positive-hinge magnitude",s.Rational(num,den),"edge tests",tests)
                found=True
                break
        if found: break
    if not found:
        for i,(r,t) in enumerate(zip(v0,v1)):
            print(name,"edge",i,"gap coefficients at b=0",r,"coefficient slopes",t)
```
