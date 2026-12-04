```python
# Track the pressure Hessian at the fixed origin, anchored to its calibrated
# initial value. Separate distortion of the initial full-space source from
# the genuinely new source. Charge the prefix with K(3/5,s), not K(t,s).
from fractions import Fraction as F
from math import isqrt

def ru(a):
    a=F(a)*10**12
    n=isqrt(a.numerator//a.denominator)
    return F(n+(n*n<a),10**6)

def up(a,k=10**6):
    return F(-(-a.numerator*k//a.denominator),k)

R=[1,3,9,27,64]
G=[13,761,908,677,2758]
H=[1049,137516,54670,13579,387]
Q=[35,12542,17840,9904,1346243]
DQ=[525,277905,131768,24385,277394]
D=[22,10834,15410,8555,694109]

def holder(s,h):
    # Within one zero-extended support use min(2 sup, Lip*distance).
    # If two distinct supports are hit, use their actual separation.
    return max([ru(2*a*b) for a,b in zip(s,h)]+[
        (s[i]+s[j])*ru(1/(R[j]-F(2001,1000)*R[i]))
        for i in range(5) for j in range(i+1,5)])

X=tuple(map(F,[
    max(G),holder(G,H),F(3054618,1024),
    max(Q),holder(Q,DQ),F(1089700472,1024),
    max(D),holder(D,[2*g*h for g,h in zip(G,H)]),F(622118707,1024),
    1701,0,0,0,0,1,0]))
# The last seven variables are the strain bound, the three norms of
# q-q0∘Xflow^{-1}, ∫strain, exp(3∫strain), and the transported far-field cost.
k0,op,kzz=map(ru,[F(6,5),F(2,3),F(4,5)])
z=F(3,2)
Calpha=4*k0*ru(z)+(2*ru(F(54,7))+ru(F(2,5)))*ru(1/z)
splits=[(2*F(2)**i,F(1387,1000)*(j-i),F(8)**(3-j)/3)
        for i in range(-7,6) for j in range(max(i,0),7)]
def newton(q,c,m):
    return min(a*c+b*q+d*m for a,b,d in splits)

# On labels outside the affine ball:
# ∫ |q0(y)|/(4π|y|³) dy <= Σ||q0||collar log(2(1+eps)).
# For k(y)=(3 n_z²-1)/|y|³, |grad k|<=6/|y|⁴.
# Along each path |u(X)|<=G|X|, |X|>=exp(-∫strain)|y|. Thus the
# absolute change of the kernel, integrated against |q0|, is bounded
# by the time integral of 6*G*exp(3∫strain) times this weighted mass.
far_mass=F(694,1000)*sum(Q)

def rates(X):
    g,b,l,q,c,m,d,h,n,W,qe,ce,me,S,L,far=X
    W=min(W,op*g)
    q,c,m=min(q,g*g),min(c,2*g*b),min(m,g*l)
    d,h,n=min(d,g*g),min(h,2*g*b),min(n,g*l)
    T=newton(q,c,m)
    f,fb,fl=d+k0*T,h+Calpha*c,n+op*m
    v=2*g*f
    vb=2*(b*f+g*fb)
    vl=2*min(g*fl,l*f)
    # D_t(q-q0∘Xflow^{-1})=2 tr(A D_t A). The same three source
    # bounds also hold for dev(A²) with Frobenius output.
    dx=(f,fb+W*b/2,min(fl,W*l),v,vb+W*c/2,vl,v,vb+W*h/2,vl,
        op*f,v,vb+W*ce/2,vl,W,3*W*L,6*g*L*far_mass)
    # q0=-1/2 in B1. Its transported constant ball contains B_exp(-S)
    # and lies in B_exp(S). The PV on the inscribed ball vanishes, and
    # integration over the remaining annulus costs <= (1/2)*2*S*kzz.
    # The contact term for this transported source at zero is unchanged.
    material=qe/3+kzz*newton(qe,ce,me)
    shape=kzz*S+far
    return dx,(q/3+kzz*T,material,shape)

T=F(3,5)
def kernel(s):
    return ((1-s)**2/(1-T)-(1-T)**2/(1-s))/3

t=F(0); step=0
J=V=F(1)
fixed=loss=dloss=F(0)
pieces=[F(0)]*3
fixed_crossed=False
lastfixed=lastmoving=None
dt0=F(1,10**7)
while t<F(1,1000):
    d0,_=rates(X)
    dt=dt0
    while True:
        roof=tuple(up(a+2*dt*v)+F(1,10**6) for a,v in zip(X,d0))
        dr,(P,new,transport)=rates(roof)
        nxt=tuple(up(a+dt*v) for a,v in zip(X,dr))
        if all(a<b for a,b in zip(nxt,roof)): break
        dt/=2
        if dt<dt0/2**30: raise ArithmeticError(("step too small",t))
    end=t+dt
    delta=new+transport
    pabs=min(P,2+delta)
    assert pabs*dt**2<2
    jroof=up((J+dt*V)/(1-pabs*dt**2/2),10**12)
    V=up(V+dt*pabs*jroof,10**10)
    J=jroof
    ref=2/(1-end)**2-2
    # J>0 as the axial derivative of the symmetry-preserving flow.
    # Either the absolute Hessian bound or the anchored increase bounds
    # the signed defect from above. Keep the signs of the initial terms.
    strength=jroof*min(P+2+ref,delta+ref)
    oldfixed=fixed
    fixed=up(fixed+dt*kernel(t)*strength,10**12)
    loss=up(loss+dt*dloss+dt**2*strength/2,10**12)
    dloss=up(dloss+dt*strength,10**12)
    moving=up(loss/(1-end),10**9)
    if not fixed_crossed:
        for i,val in enumerate([new,transport,ref]):
            pieces[i]=up(pieces[i]+dt*kernel(t)*jroof*val,10**12)
        if fixed>=F(1,2):
            fixed_crossed=True
            print("fixed-T prefix upper first crosses 1/2 on",t,end)
            print("prefix upper before, after:",up(oldfixed),up(fixed))
            print("anchored charges: new pressure source, advected initial source, reference:",
                  [up(v) for v in pieces])
        else: lastfixed=(end,up(fixed,10**9))
    if moving<F(1,2): lastmoving=(end,moving)
    X,t=nxt,end
    step+=1
    if moving>=F(1,2):
        print("moving-endpoint upper first crosses 1/2 at",t,"upper",moving)
        print("accepted steps:",step,"last |Du| and |pzz| roofs:",up(X[0],1),up(pabs,1))
        break
print("last fixed-T prefix below margin:",lastfixed)
print("last moving endpoint below margin:",lastmoving)
print("strong branch controlled through:",t)
```
