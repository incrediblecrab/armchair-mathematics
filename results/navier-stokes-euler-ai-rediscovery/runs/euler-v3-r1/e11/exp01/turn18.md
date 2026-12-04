```python
# Localize the material increment of Du itself. A particle near the affine
# ball need not be charged the sup norm of the pressure Hessian on the
# toroidal shell. The estimates below still include that shell, all gaps,
# and the unbounded exterior in every local Hessian bound.
from fractions import Fraction as F
from math import isqrt

def ru(v):
    x=F(v)*10**12
    n=isqrt(x.numerator//x.denominator)
    return F(n+(n*n<x),10**6)
def up(x,k=10**6): return F(-(-x.numerator*k//x.denominator),k)
def log2roof(x):
    j=0
    while 2**j<x: j+=1
    return j*F(694,1000)

R=[1,3,9,27,64]
G=[13,761,908,677,2758]
H=[1049,137516,54670,13579,387]
Q=[35,12542,17840,9904,1346243]
DQ=[525,277905,131768,24385,277394]
D=[22,10834,15410,8555,694109]
ag=[3,49,58,43,539]
aq=[4,500,711,395,143688]
def holder(s,h):
    return max([ru(2*a*b) for a,b in zip(s,h)]+[
        (s[i]+s[j])*ru(1/(R[j]-F(2001,1000)*R[i]))
        for i in range(5) for j in range(i+1,5)])
X=tuple(map(F,[max(G),holder(G,H),F(3054618,1024),
               max(Q),holder(Q,DQ),F(1089700472,1024),
               max(D),holder(D,[2*g*h for g,h in zip(G,H)]),F(622118707,1024),
               1701,0,0,1,0,0,0,0,0,0]+[0]*5))
k0,op,kzz,kabs=map(ru,[F(6,5),F(2,3),F(4,5),6])
z=F(3,2)
Calpha=4*k0*ru(z)+(2*ru(F(54,7))+ru(F(2,5)))*ru(1/z)
lg=F(1387,1000)
mlog=F(694,1000)
splits=[(2*F(2)**i,lg*(j-i),F(8)**(3-j)/3)
        for i in range(-7,6) for j in range(max(i,0),7)]
def newton(q,c,m): return min(a*c+b*q+d*m for a,b,d in splits)

# Each bounded label band contains just one occupied collar. Each of the
# five new unknowns bounds |A(X(a),t)-A0(a)| uniformly in its band.
bd=list(map(F,[0,F(9,4),F(15,2),23,59,144]))
shell=[(F(0),F(1),F(1,2),F(2),None,None,0)]+[
    (F(r),F(2001,1000)*r,F(q),F(g),F(qq),F(aa),j)
    for j,(r,q,g,qq,aa) in enumerate(zip(R,Q,G,aq,ag))]
# Precompute constants for the nonsingular estimates. For separated
# labels, |X(b)-X(a)| >= |b-a|/L. The initial ball has weight volume
# <=1/3; a collar's weighted launch moments were enclosed in turn 15.
setup=[]
for i in range(5):
    rows=[]
    for lo,hi,q,g,qq,aa,j in shell:
        dist=max(bd[i]-hi,lo-bd[i+1],0)
        factor=None
        if dist>0:
            ratio=(hi/dist if bd[i]>hi else lo/dist)
            factor=(1/(3*dist**3) if qq is None else ratio**3)
        rows.append((dist<=F(1,4),log2roof(4*(bd[i+1]+hi)),factor,hi,q,g,qq,aa,j))
    setup.append(rows)

def rates(X):
    g,b,l,q,c,mq2,d,h,n,W,ce,S,L,m,m2,even,tor,vel,shape=X[:19]
    u=[min(v,m) for v in X[19:]]
    W=min(W,op*g)
    q,c,mq2=min(q,g*g),min(c,2*g*b),min(mq2,g*l)
    d,h,n=min(d,g*g),min(h,2*g*b),min(n,g*l)
    T=newton(q,c,mq2)
    f,fb,fl=d+k0*T,h+Calpha*c,n+op*mq2
    P,PF=q/3+kzz*T,q*ru(F(1,3))+k0*T
    v,vb,vl=2*g*f,2*(b*f+g*fb),2*min(g*fl,l*f)
    dtTor=2*even*(3*(710150+2*539*u[4]+mlog*u[4]**2)+PF*mlog)
    dx=[f,fb+W*b/2,min(fl,W*l),v,vb+W*c/2,vl,v,vb+W*h/2,vl,
        op*f,vb+W*ce/2,W,W*L,f,fl,f+2*g*g,dtTor,L*(P+g*g),
        6*L**4*(sum([2,3468,5883,2434])+sum(aq)*vel)]
    # For |X(b)-X(a)|<=1/(4*exp(int W)), nearby labels differ by
    # at most 1/4. Use mean subtraction on radius 4^-k times this
    # radius, then absolute angular integration out to the near edge.
    # Beyond that edge split q=q0+2tr(A0*increment)+tr(increment²).
    inc_far=k0*m*m*(10*mlog+S)+kabs*(1024*m2)**2/(12*256**3)
    for i,rows in enumerate(setup):
        adj=max(u[max(0,i-1):min(5,i+2)]+([m] if i==4 else []))
        near=adj**2
        far=inc_far
        for touch,logcut,factor,hi,qj,gj,qmass,amass,j in rows:
            hq=qj+2*gj*u[j]
            if touch: near=max(near,adj**2+hq)
            mass=(hq/3 if qmass is None else hi**3*(qmass+2*amass*u[j]))
            # Each option splits the far integral into an annulus and
            # an absolute-volume tail, or uses the known separation.
            this=k0*hq*(logcut+2*S)
            if factor is not None:
                this=min(this,kabs*L**3*factor*
                         (hq if qmass is None else qmass+2*amass*u[j]))
            for k in (3,5,7,9):
                this=min(this,k0*hq*k*mlog+kabs*mass*L**3*64/F(8)**k)
            far+=this
        loc=k0*min(c/F(2)**k+min(q,near)*lg*k for k in range(12))+far
        dx.append(min(f,D[i]+2*G[i]*u[i]+u[i]**2+loc))
    ec=4*u[0]+u[0]**2
    cc=min(ce,2*(2+u[0])*b)
    core=ec/3+kzz*min(2*cc/F(2)**i+(S+lg*i)*ec for i in range(1,28)
                        if F(4)**i>=L)
    options=[]
    for k in (8,9,10,11,12):
        # The collar-quadratic term in band 4 is overcounted, never
        # omitted. All vacuum inside the split is charged.
        inner=2*L**3*(2*sum(a*v for a,v in zip(ag[:4],u[:4]))+
                       sum(log2roof(bd[i+1]/max(1,bd[i]))*u[i]**2 for i in range(5))+
                       log2roof(2**k/bd[-1])*m**2)
        tail=2*L**3*(1024*m2)**2/(12*2**(3*k))
        options.append((inner+tail,inner,tail))
    _,inner,tail=min(options)
    outer=2*L**3*min(tor,2*539*u[4]+mlog*u[4]**2)
    return dx,(kzz*S+shape,core,inner,outer,tail),P

T=F(3,5)
def kernel(s): return ((1-s)**2/(1-T)-(1-T)**2/(1-s))/3
t=F(0); dt=F(1,10**7)
J=V=F(1)
parts=[F(0)]*6
for step in range(1,451):
    d0,_,_=rates(X)
    roof=tuple(up(a+2*dt*v)+F(2,10**6) for a,v in zip(X,d0))
    for it in range(12):
        dr,cs,P=rates(roof)
        nxt=tuple(up(a+dt*v) for a,v in zip(X,dr))
        if all(a<b for a,b in zip(nxt,roof)): break
        roof=tuple(y if b<y else up(a+2*(b-a))+F(2,10**6)
                   for a,b,y in zip(X,nxt,roof))
    else:
        print("rejected box at",t)
        break
    end=t+dt
    pabs=min(P,2+sum(cs))
    assert dt**2*pabs<2
    J=up((J+dt*V)/(1-dt**2*pabs/2),10**12)
    V=up(V+dt*pabs*J,10**12)
    old=sum(parts)
    parts=[up(a+dt*kernel(t)*J*v,10**12) for a,v in zip(parts,(*cs,2/(1-end)**2-2))]
    if sum(parts)>=F(1,2):
        print("last fixed-T prefix below margin",t,up(old,10**9))
        print("first prefix upper above margin",end,up(sum(parts),10**9))
        print("charges: advected, core, inner+vacuum, toroidal, tail, reference",
              [up(a,10**6) for a in parts])
        print("material Du increment roofs by radial label band",[up(a,1) for a in nxt[19:]])
        break
    X,t=nxt,end
```
