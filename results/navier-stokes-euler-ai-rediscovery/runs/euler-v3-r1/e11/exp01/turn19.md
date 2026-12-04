```python
# Use zero vorticity on vacuum labels to keep the sign of tr((Du)^2).
# Bound the exterior gradient increment in its own band, rather than charging
# the whole exterior the largest gradient increment on an occupied collar.
from fractions import Fraction as F
from math import isqrt

def ru(v):
    x=F(v)*10**12
    n=isqrt(x.numerator//x.denominator)
    return F(n+(n*n<x),10**6)
def up(x,k=10**6):
    return F(-(-x.numerator*k//x.denominator),k)
def logroof(v):
    v=F(v)
    assert v>=1
    k=0
    while v>=2:
        v/=2
        k+=1
    z=(v-1)/(v+1)
    return up(k*F(693148,10**6)+2*(z+z**3/(3*(1-z*z))))

R=[1,3,9,27,64]
G=[13,761,908,677,2758,0]
H=[1049,137516,54670,13579,387]
Q=[35,12542,17840,9904,1346243,0]
DQ=[525,277905,131768,24385,277394]
D=[22,10834,15410,8555,694109,0]
ag=[3,49,58,43,539]
aq=[4,500,711,395,143688]
def holder(s,h):
    return max([ru(2*a*b) for a,b in zip(s,h)]+[
        (s[i]+s[j])*ru(1/(R[j]-F(2001,1000)*R[i]))
        for i in range(5) for j in range(i+1,5)])
X=tuple(map(F,[max(G),holder(G,H),F(3054618,1024),
               max(Q),holder(Q,DQ),F(1089700472,1024),
               max(D),holder(D,[2*g*h for g,h in zip(G,H)]),F(622118707,1024),
               1701,0,0,1,0,0,0,0,0,0]+[0]*6))
k0,op,kzz,kabs=map(ru,[F(6,5),F(2,3),F(4,5),6])
z=F(3,2)
Calpha=4*k0*ru(z)+(2*ru(F(54,7))+ru(F(2,5)))*ru(1/z)
lg=F(1387,1000)
mlog=F(694,1000)
splits=[(2*F(2)**i,lg*(j-i),F(8)**(3-j)/3)
        for i in range(-7,6) for j in range(max(i,0),7)]
def newton(q,c,m): return min(a*c+b*q+d*m for a,b,d in splits)

bd=list(map(F,[0,F(9,4),F(15,2),23,59,144]))
shell=[(F(0),F(1),F(1,2),F(2),None,None,0)]+[
    (F(r),F(2001,1000)*r,F(q),F(g),F(qq),F(aa),j)
    for j,(r,q,g,qq,aa) in enumerate(zip(R,Q,G,aq,ag))]
setup=[]
for i in range(6):
    rows=[]
    for lo,hi,q,g,qq,aa,j in shell:
        dist=max(bd[i]-hi,(lo-bd[i+1]) if i<5 else 0,0)
        factor=None
        if dist>0:
            ratio=(hi/dist if bd[i]>hi else lo/dist)
            factor=(1/(3*dist**3) if qq is None else ratio**3)
        cut=logroof(4*(bd[i+1]+hi)) if i<5 else None
        rows.append((dist<=F(1,4),cut,factor,hi,q,g,qq,aa,j))
    setup.append(rows)
# The deformed image of any label annulus [a,b] is inside the physical
# annulus [a exp(-S),b exp(S)]. On vacuum, A is symmetric, so q=|A|²>=0.
# Both angular means of (3 cos²(theta)-1)_± equal 2/(3 sqrt(3)).
# Thus *either sign* of its integral costs <=0.385 sup(q)*(log(b/a)+2S).
vaclogs=[[] for _ in R]
for i,r in enumerate(R):
    if max(1,bd[i])<r:
        vaclogs[i].append(logroof(F(r)/max(1,bd[i])))
    if 2*r<bd[i+1]:
        vaclogs[i].append(logroof(bd[i+1]/(2*r)))
tailopts=[(logroof(F(2**j,144)),F(1024**2,6*2**(3*j))) for j in range(8,15)]
cpos=F(385,1000)
assert cpos*cpos>F(4,27)
# Initial angular speed on toroidal labels: psi(s)/s has maximum left
# of 25/16, since its derivative has the sign of -11s²+21s-6.
assert -11*F(25,16)**2+21*F(25,16)-6<0
assert F(3620000,64)*F(25,16)**3/256*(1+F(1,2**512))<850

def rates(X):
    g,b,l,q,c,mq2,d,h,n,W,ce,S,L,m,m2,even,tor,vel,shape=X[:19]
    u=[min(v,m) for v in X[19:]]
    m=min(m,max(u))
    g=min(g,max(a+v for a,v in zip(G,u)))
    W=min(W,op*g)
    q=min(q,g*g,max(qq+2*gg*v+v*v for qq,gg,v in zip(Q,G,u)))
    d=min(d,g*g,max(dd+2*gg*v+v*v for dd,gg,v in zip(D,G,u)))
    c,mq2=min(c,2*g*b),min(mq2,g*l)
    h,n=min(h,2*g*b),min(n,g*l)
    T=newton(q,c,mq2)
    f,fb,fl=d+k0*T,h+Calpha*c,n+op*mq2
    P,PF=q/3+kzz*T,q*ru(F(1,3))+k0*T
    v,vb,vl=2*g*f,2*(b*f+g*fb),2*min(g*fl,l*f)
    locs=[]
    inc_far=k0*m*m*(10*mlog+S)+kabs*(1024*m2)**2/(12*256**3)
    for i,rows in enumerate(setup):
        adj=max(u[max(0,i-1):min(6,i+2)])
        near,far=adj**2,inc_far
        for touch,cut,factor,hi,qj,gj,qmass,amass,j in rows:
            hq=qj+2*gj*u[j]
            if touch: near=max(near,adj**2+hq)
            mass=(hq/3 if qmass is None else hi**3*(qmass+2*amass*u[j]))
            opts=[k0*hq*k*mlog+kabs*mass*L**3*64/F(8)**k for k in (3,5,7,9)]
            if cut is not None: opts.append(k0*hq*(cut+2*S))
            if factor is not None:
                opts.append(kabs*L**3*factor*(hq if qmass is None else qmass+2*amass*u[j]))
            far+=min(opts)
        loc=k0*min(c/F(2)**k+min(q,near)*lg*k for k in range(12))+far
        locs.append(min(f,D[i]+2*G[i]*u[i]+u[i]**2+loc))
    dtTor=2*even*(3*(710150+2*539*u[4]+mlog*u[4]**2)+PF*mlog)
    # Angular momentum transport and preservation of the symmetry axis
    # give |Omega|<=850 L² on these labels. Projection onto the evolving
    # meridian-azimuth diagonal blocks costs at most 2|Omega||A|.
    deven=locs[4]+2*min(g,850*L**2)*(G[4]+u[4])
    dx=[f,fb+W*b/2,min(fl,W*l),v,vb+W*c/2,vl,v,vb+W*h/2,vl,
        op*f,vb+W*ce/2,W,W*L,f,fl,deven,dtTor,L*(P+g*g),
        6*L**4*(sum([2,3468,5883,2434])+sum(aq)*vel)]+locs
    ec=4*u[0]+u[0]**2
    cc=min(ce,2*(2+u[0])*b)
    core=ec/3+kzz*min(2*cc/F(2)**i+(S+lg*i)*ec for i in range(1,28)
                        if F(4)**i>=L)
    # Occupied collars need the absolute angular mean, at most 2*cpos.
    # Their terms linear in A0 are bounded by the launch moments.
    occupied=sum(4*L**3*ag[i]*u[i]+2*cpos*(mlog+2*S)*u[i]**2 for i in range(4))
    outer=min(2*L**3*tor,4*L**3*ag[4]*u[4]+2*cpos*(mlog+2*S)*u[4]**2)
    gaps=cpos*sum((ell+2*S)*u[i]**2 for i,row in enumerate(vaclogs) for ell in row)
    exterior=min(cpos*(ell+2*S)*u[5]**2+k*L**3*m2**2 for ell,k in tailopts)
    return dx,(kzz*S+shape,core,occupied,gaps,outer,exterior),P

T=F(3,5)
def kernel(s): return ((1-s)**2/(1-T)-(1-T)**2/(1-s))/3
t=F(0); dt=F(1,10**7)
J=V=F(1)
parts=[F(0)]*7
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
        print("rejected norm box at",t)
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
        print("advected, core, occupied inner, vacuum gaps, toroidal, exterior, reference:",
              [up(a,10**6) for a in parts])
        print("six material gradient increment roofs:",[up(a,1) for a in nxt[19:]])
        break
    X,t=nxt,end
```
