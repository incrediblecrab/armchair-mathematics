```python
import math
from fractions import Fraction as F
import sympy as sp

# A uniform near-rank-one exclusion for arbitrary finite lists, including
# lists whose angular separations and number of frames vary with b/a.
# Gauge: first-quadrant p=(1,x)/sqrt(1+x^2), X=A+, Y=A-, L=(B1,-B2).
# The two signed Bob slopes are w=y,-1/y. Put z=(b/a)^2.
x,y,w,z = sp.symbols("x y w z", positive=True)
def jet(e):
    f = ((1+z*x*w)*sp.sqrt(1+z*x*x)
         + e*(-x+z*w)*sp.sqrt(x*x+z))/((1+x*x)*(1+z)*sp.sqrt(1+z*w*w))
    return sp.factor(f.subs(z,0)),sp.factor(sp.diff(f,z).subs(z,0))
X0,X1 = jet(1)
Y0,Y1 = jet(-1)
c = (1-x*x)/(1+x*x)
s = 2*x/(1+x*x)
a = (1+w*w)/2
dcos = (c*(1-y*y)+2*s*y)/(1+y*y)
assert sp.factor(X0-c)==0 and Y0==1 and sp.factor(Y1+a)==0
for v,sg in [(y,1),(-1/y,-1)]:
    assert sp.factor((X1+2*c-sg*a*dcos).subs(w,v))==0
print("Exact first-order identities verified for both entries of every cross block.")

# eta = minimum squared coordinate of the unit frames.
# delta = min(1-|cos(2 theta_i-2 theta_j)|) over distinct frames, or 1.
# On the complex disk |z|<=eta/2, each square-root ratio in a normalized
# entry is <=2|u_x/v_x|; |u_x v_x+zu_y v_y|<=3|u_x v_x|/2; and
# 1/|1+z|<=4/3. Summing over u=p_i,q_i gives |C|<=4.
# Hence every first-order Taylor remainder is <=T*z^2 for 0<=z<=eta/4,
# where T=32/eta^2, by Cauchy's estimate and a geometric series.
#
# Model: m_r=C[Y_owner,r], q=T*z^2. Give mass q to each rare event i
# on which only Y_i is negative. Set its conditional L_r mean to
# (m_r-C[Y_i,r])/(2q). These are in [-1,1] by the common Y jet.
# The means within each pair sum to >=0 since W(v1-v2) is a positive
# multiple of Y_owner, and to zero for the owner's pair. Use ++,-+,+-
# with those means and choose X to saturate. On all remaining mass
# use only ++ defaults and one-flip Bob strings, with all Y positive.
# Write mu_i^0=C[X_i,2i]+m_{2i}-1 and p'_r=(1-m_r)/2.
# Removing the rare events shifts the required bulk unconditional X mean
# by <=3kq and each one-flip probability by <=kq. The following
# lower bounds suffice for flip masses, non-owner conditional X means,
# and default conditional X means, respectively:
# z/2-(1+2k)*T*z^2
# z*delta/2-(4+6k)*T*z^2
# 2*eta-k*z/eta-(2+6k)*T*z^2.
# The two owner constraints are exact identities by planted CHSH equality.

def parameters(slopes):
    k=len(slopes)
    eta=min(min(1,t*t)/(1+t*t) for t in slopes)
    pairs=[((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in slopes]
    delta=min((1-abs(c*d+s*h) for i,(c,s) in enumerate(pairs)
               for d,h in pairs[:i]),default=F(1))
    assert eta>0 and delta>0
    T=32/eta**2
    d=delta/(4*(4+6*k)*T)
    assert d<=eta/4
    assert F(1,2)-(1+2*k)*T*d>0
    assert delta/2-(4+6*k)*T*d==delta/4
    assert 2*eta-k*d/eta-(2+6*k)*T*d*d>eta
    return eta,delta,T,d

H=1<<160
def sqrtbox(x):
    n=math.isqrt(H*H*x.numerator//x.denominator)
    return F(n,H),F(n+int(n*n*x.denominator!=H*H*x.numerator),H)
def sc(k,b):
    return min(k*b[0],k*b[1]),max(k*b[0],k*b[1])
def plus(a,b):
    return a[0]+b[0],a[1]+b[1]
def neg(a):
    return -a[1],-a[0]
one=(F(1),F(1))

def endpoint(slopes,z,T):
    k=len(slopes)
    ws=[v for t in slopes for v in (t,-1/t)]
    X,Y=[],[]
    for x in slopes:
        rows=[[],[]]
        for w in ws:
            f=sc((1+z*x*w)/((1+x*x)*(1+z)),sqrtbox((1+z*x*x)/(1+z*w*w)))
            g=sc((-x+z*w)/((1+x*x)*(1+z)),sqrtbox((x*x+z)/(1+z*w*w)))
            rows[0].append(plus(f,g))
            rows[1].append(plus(f,neg(g)))
        X.append(rows[0]);Y.append(rows[1])
    q=T*z*z
    m=[Y[r//2][r] for r in range(2*k)]
    flip=[plus(one,neg(t)) for t in m]
    total=(F(0),F(0))
    for t in flip:
        total=plus(total,t)
    slack=None
    def ck(v):
        nonlocal slack
        assert v>0
        slack=min(slack,v) if slack is not None else v
    for r in range(2*k):
        ck((flip[r][0]-2*k*q)/z)
    for i in range(k):
        mu=plus(plus(X[i][2*i],m[2*i]),neg(one))
        ck(1-max(map(abs,mu))-total[1]-4*k*q)
        for r in range(2*k):
            if i==r//2:
                continue
            ck(2*q-max(map(abs,plus(m[r],neg(Y[i][r])))))
            h=plus(mu,neg(X[i][r]))
            ck((flip[r][0]-max(map(abs,h))-6*k*q)/z)
    return slack

for fs in [[(143,24),(55,48),(5,12)],[(40,9),(5,12),(15,8),(9,40),(21,20),(24,7),(35,12)]]:
    slopes=[F(j,i) for i,j in fs]
    eta,delta,T,d=parameters(slopes)
    a=endpoint(slopes,d,T)
    print("FRAME-UNIFORM CERTIFICATE",len(fs),"eta",eta,"delta",delta,
          "z through",d,"direct endpoint checks positive",a>0,flush=True)

# Growing lists of genuinely rational unit vectors: tan(theta_j/2)=(k+j)/(4k).
# eta>=1/5; for distinct frames both |sin(theta_i-theta_j)| and
# |cos(theta_i-theta_j)| are >=1/(4k), by the rational half-angle identities.
# Thus delta>=1/(8k^2), and every k>=1 is covered up to z=1/(256000*k^3).
for k in (3,4,5,6,7,12,24,48):
    ts=[F(k+j,4*k) for j in range(k)]
    slopes=[2*t/(1-t*t) for t in ts]
    eta,delta,T,d=parameters(slopes)
    assert eta>=F(1,5) and delta>=F(1,8*k*k)
    uniform=F(1,256000*k**3)
    assert d>=uniform
    slack=endpoint(slopes,uniform,T)
    print("growing k",k,"uniform z",uniform,"all exact endpoint checks positive",slack>0,flush=True)
```
