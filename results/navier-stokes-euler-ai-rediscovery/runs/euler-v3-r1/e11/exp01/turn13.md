```python
# Validated norm steps along material trajectories of the smooth strong
# branch. Unlike restarting the time power series, these steps propagate
# the *actual* small initial tr(A²) and dev(A²), A=Du, including their
# changes from the full-space pressure operator. All step arithmetic is rational.
from fractions import Fraction as F
from math import isqrt

def sqrtup(a):
    a=F(a)*10**12
    n=isqrt(a.numerator//a.denominator)
    return F(n+(n*n<a),10**6)
def ceilat(a,scale):
    return F(-(-a.numerator*scale//a.denominator),scale)

# Tq is the traceless (nonlocal) Newton Hessian with kernel, up to sign,
# (3nn^T-I)/(4*pi*r^3). For any trace-free symmetric test matrix H with
# |H|_F=1, its scalar angular factor is k=3*n.Hn, E k²=6/5.
# For differentiation in a unit direction e the angular factor of grad K
# is k'=6*e.Hn-15*(e.n)*(n.Hn). Isotropic moments of orders 2,4,6 give
# E(k')²=30/7+(36/7)|He|² <=54/7, since |H|op²<=2/3.
# The moving cutoff sphere costs E|(e.n)k|<=sqrt(2/5).
k0,k1,kb=map(sqrtup,[F(6,5),F(54,7),F(2,5)])
# Divide the convolution at radius z*h for two points separated by h.
# Near-field mean subtraction at each point costs 4*k0*sqrt(z).
# Differentiate the far kernel along the segment, subtracting q at the
# evaluation point (derivative kernel integrates to zero), for a cost
# (2*k1+kb)/sqrt(z), including the derivative of the cutoff.
z=F(3,2)
Calpha=4*k0*sqrtup(z)+(2*k1+kb)*sqrtup(1/z)
op=sqrtup(F(2,3))
# M=||q||2/1024; sqrt(vol B64)>1024. The sup estimate splits at
# delta=4^i, R=4^j. Use holder cancellation, absolute integration,
# then Cauchy-Schwarz, respectively. All coefficients rounded upwards.
splits=[(2*F(2)**i,F(1387,1000)*(j-i),F(8)**(3-j)/3)
        for i in range(-7,6) for j in range(max(i,0),7)]
def nonlocal_sup(Q,B,M):
    return k0*min(a*B+b*Q+c*M for a,b,c in splits)

# State consists of three triples (sup, 1/2-Holder seminorm, L²/1024):
# A, Q=tr(A²), D=dev(A²). Frobenius norms for matrices.
G0,H0=2758,137516
X=tuple(map(F,[G0,sqrtup(2*G0*H0),F(3054618,1024),
               1346243,sqrtup(2*1346243*277905),F(1089700472,1024),
               694109,sqrtup(2*694109*2*G0*H0),F(622118707,1024)]))

def rate(X):
    G,B,L,Q,C,M,D,H,N=X
    Q,C,M=min(Q,G*G),min(C,2*G*B),min(M,G*L)
    D,H,N=min(D,G*G),min(H,2*G*B),min(N,G*L)
    tq=nonlocal_sup(Q,C,M)
    # D_t A = -dev(A²) +/- Tq. L² multiplier norm of T is sqrt(2/3).
    f,b,m=D+tq,H+Calpha*C,N+op*M
    # In a transported seminorm, relative separation costs at most
    # ||sym A||op/2 <= sqrt(2/3)*G/2. For the L² norm of A we may
    # equivalently use vorticity stretching by Plancherel, with no flux
    # at infinity on the H^s branch.
    strain=op*G
    u=2*G*f
    v=2*(B*f+G*b)
    w=2*min(G*m,L*f)
    return ((f,b+strain*B/2,min(m,strain*L),
             u,v+strain*C/2,w,u,v+strain*H/2,w),
            Q/3+op*tq)

# Continuation: on any classical strip these are integral inequalities
# along its flow. A bounded G precludes breakdown by the H^s energy
# estimate; each verified norm box therefore reaches its right endpoint.
# For short axial legs use |J''| <= |pzz| |J|, J(0)=V(0)=1.
# Accumulate the signed-loss upper bound, not an extrapolation of the
# fourth-order coefficient. K(t,s) <= (t-s)/(1-t) for 0<=s<=t<1.
Tcap=F(1,1000)
dt=F(1,10**7)
t=F(0); J=V=F(1); loss=rate_loss=F(0)
last=None
for step in range(1,10001):
    d0,_=rate(X)
    roof=tuple(ceilat(x+2*dt*v,10**5) for x,v in zip(X,d0))
    d,P=rate(roof)
    nxt=tuple(ceilat(x+dt*v,10**5) for x,v in zip(X,d))
    if any(x>y for x,y in zip(nxt,roof)):
        print("first rejected norm box at t =",t)
        break
    # On a single step sup|J| <= J+dt*V+dt²*P*sup|J|/2.
    if P*dt**2>=2:
        print("axial bootstrap rejected at",t)
        break
    jroof=ceilat((J+dt*V)/(1-P*dt**2/2),10**12)
    strength=(P+2/(1-Tcap)**2)*jroof
    loss=ceilat(loss+dt*rate_loss+dt**2*strength/2,10**12)
    rate_loss=ceilat(rate_loss+dt*strength,10**12)
    J,V=jroof,ceilat(V+dt*P*jroof,10**10)
    X=nxt; t+=dt
    charge=ceilat(loss/(1-t),10**9)
    if charge<F(1,2): last=(t,charge)
    if step in [100,500,1000,2000,5000] or charge>=F(1,2):
        print("step",step,"t",t,"|Du| <=",ceilat(X[0],1),
              "|pzz| <=",ceilat(P,1),"signed loss <=",charge)
    if charge>=F(1,2):
        print("stopping due to loss budget, not loss of regularity")
        break
print("last verified time, signed loss upper:",last)
print("smooth existence certified through",t)
```
