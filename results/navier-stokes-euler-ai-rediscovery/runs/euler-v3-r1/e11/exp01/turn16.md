```python
# Full-space pressure prefix in material coordinates. Separate the affine
# ball, inner collars, toroidal collar, intervening vacuum, and infinite
# tail. In the toroidal collar the launch value of D_t tr(A²) vanishes:
# A is off-block in (meridian,azimuth), whereas Hess p is block diagonal.
from fractions import Fraction as F
from math import isqrt, factorial

def ru(v):
    x=F(v)*10**12
    n=isqrt(x.numerator//x.denominator)
    return F(n+(n*n<x),10**6)
def up(x,k=10**6):
    return F(-(-x.numerator*k//x.denominator),k)

R=[1,3,9,27,64]
G=[13,761,908,677,2758]
H=[1049,137516,54670,13579,387]
Q=[35,12542,17840,9904,1346243]
DQ=[525,277905,131768,24385,277394]
D=[22,10834,15410,8555,694109]
def holder(s,h):
    return max([ru(2*a*b) for a,b in zip(s,h)]+[
        (s[i]+s[j])*ru(1/(R[j]-F(2001,1000)*R[i]))
        for i in range(5) for j in range(i+1,5)])
X=tuple(map(F,[max(G),holder(G,H),F(3054618,1024),
               max(Q),holder(Q,DQ),F(1089700472,1024),
               max(D),holder(D,[2*g*h for g,h in zip(G,H)]),F(622118707,1024),
               1701,0,0,1,0,0,0,0,0,0]))
# Additional variables W, ce, S, L, m, m2, even, tor, vel, shape:
# W=strain roof; ce=[q-q0∘X^-1]_(1/2); S=∫W; L>=exp(S);
# m,m2 bound ||A∘X-A0||inf and its L²/1024; even bounds the block
# diagonal part of A on the toroidal labels; tor bounds ∫|q∘X-q0|dμ
# there. vel and shape control advection of the original source.
k0,op,kzz=map(ru,[F(6,5),F(2,3),F(4,5)])
z=F(3,2)
Calpha=4*k0*ru(z)+(2*ru(F(54,7))+ru(F(2,5)))*ru(1/z)
lg=F(1387,1000)
splits=[(2*F(2)**i,lg*(j-i),F(8)**(3-j)/3)
        for i in range(-7,6) for j in range(max(i,0),7)]
def newton(q,c,m): return min(a*c+b*q+d*m for a,b,d in splits)
mlog=F(694,1000)
mq=sum([4,500,711,395,143688])
mv=sum([2,3468,5883,2434])
ma=sum([3,49,58,43])
RC=256
logRC=8*mlog

def rates(X):
    g,b,l,q,c,mq2,d,h,n,W,ce,S,L,m,m2,even,tor,vel,shape=X
    W=min(W,op*g)
    q,c,mq2=min(q,g*g),min(c,2*g*b),min(mq2,g*l)
    d,h,n=min(d,g*g),min(h,2*g*b),min(n,g*l)
    T=newton(q,c,mq2)
    f,fb,fl=d+k0*T,h+Calpha*c,n+op*mq2
    P=q/3+kzz*T            # uniform operator norm, by directional symmetry
    PF=q*ru(F(1,3))+k0*T   # uniform Frobenius norm
    v=2*g*f
    vb=2*(b*f+g*fb)
    vl=2*min(g*fl,l*f)
    # |Ω|=|u_phi|/r_cyl <= |A| for an axisymmetric field. Rotation
    # of the meridian frame costs <=2|Ω||A| in the even part of A.
    # tr(A³) vanishes for an off-block matrix O; subtract O³ and
    # telescope to get |tr(A³)|<=3|even A||A|².
    mAtwo=710150+2*539*m+mlog*m*m
    dtTor=2*even*(3*mAtwo+PF*mlog)
    # Ker ∂zz(1/r) has |grad Ker|<=6/r^4 and no azimuthal derivative.
    # The meridional speed at X, divided by |label|, grows at rate
    # <= L*(P+g²) by the particle equation and the rotating frame.
    dx=(f,fb+W*b/2,min(fl,W*l),v,vb+W*c/2,vl,v,vb+W*h/2,vl,
        op*f,vb+W*ce/2,W,W*L,f,fl,f+2*g*g,dtTor,L*(P+g*g),
        6*L**4*(mv+mq*vel))
    # Original affine-ball source q0=-1/2: its transported constant
    # region contains B_(1/L) and is inside B_exp(S). The annulus
    # between exp(-S) and exp(S) costs kzz*S. Other original labels
    # contribute only via 'shape'; the contact term at zero is unchanged.
    init_cost=kzz*S+shape
    # The new source in the transported affine ball has size <=4m+m².
    # On a centered ball of radius delta <= 1/L subtract q_e(0);
    # outside use the absolute angular mean bound even on a partial shell.
    ec=4*m+m*m
    cc=min(ce,2*(2+m)*b)
    core=ec/3+kzz*min(2*cc/F(2)**i+(S+lg*i)*ec for i in range(1,25)
                        if F(4)**i>=L)
    # For 1<=|label|<=RC, the weight at X is <=2 L³ times dμ.
    # Outside the toroidal collar use |q_e|<=2|A0|m+m²; charging
    # *all* log(RC) to the quadratic term only overcounts. In the
    # infinite exterior A0=0, so its contribution is bounded using
    # the material increment's L² norm: 4pi>12.
    inner=2*L**3*(2*ma*m+logRC*m*m)
    outer=2*L**3*min(tor,2*539*m+mlog*m*m)
    tail=2*L**3*(1024*m2)**2/(12*RC**3)
    return dx,(init_cost,core,inner,outer,tail),P

T=F(3,5)
def kernel(s): return ((1-s)**2/(1-T)-(1-T)**2/(1-s))/3
t=F(0); step=0
J=V=F(1); parts=[F(0)]*6
dt0=F(1,10**7)
while t<F(1,1000):
    d0,_,_=rates(X)
    dt=dt0
    while True:
        roof=tuple(up(a+2*dt*v)+F(1,10**6) for a,v in zip(X,d0))
        dr,costs,P=rates(roof)
        nxt=tuple(up(a+dt*v) for a,v in zip(X,dr))
        if all(a<b for a,b in zip(nxt,roof)): break
        dt/=2
        if dt<dt0/2**30: raise ArithmeticError(("step too small",t))
    end=t+dt
    pabs=min(P,2+sum(costs))
    assert dt*dt*pabs<2
    J=up((J+dt*V)/(1-dt*dt*pabs/2),10**12)
    V=up(V+dt*pabs*J,10**12)
    old=sum(parts)
    parts=[up(p+dt*kernel(t)*J*c,10**12) for p,c in
           zip(parts,(*costs,2/(1-end)**2-2))]
    step+=1
    if sum(parts)>=F(1,2):
        print("last fixed-T prefix below margin:",t,up(old,10**9))
        print("first upper over margin:",end,up(sum(parts),10**9),"steps",step)
        print("advected launch, core, inner+vacuum, toroidal, tail, reference:",
              [up(p,10**6) for p in parts])
        print("instantaneous pressure defect roofs:",[up(c,1) for c in costs])
        break
    X,t=nxt,end
```
