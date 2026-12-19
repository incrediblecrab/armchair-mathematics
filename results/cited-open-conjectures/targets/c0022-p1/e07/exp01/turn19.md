```python
from fractions import Fraction as F
from math import gcd, lcm
from collections import Counter
import sympy as sp

# Resolve the 55 affine lattices at d=11, beta=3 by bounding c_d
# and D=k-theta1 from actual graph multiplicity and c2>=1.
# No external valency, multiplicity, or denominator cutoff.
d,n,beta=11,9,3
A,B=[0,1],[1,0]
for v in (A,B):
    for _ in range(2,d):
        v.append(beta*v[-1]-v[-2])
drop=lambda v:n*n*v[n]-(2*n+1)*sum(v[:n])
T=F(-drop(B),drop(A))
U,V=A[5]+A[6],-B[5]-B[6]
assert (U,V,T)==(199,76,F(13679,35796))
lo,hi=T,F(1)
for _ in range(60):
    t=(lo+hi)/2
    if (A[-1]*t+B[-1])**2<=1+t: lo=t
    else: hi=t
assert F(1,3)<T<hi<F(1,2)

# Let X=S_i with the normalized shell-size distribution. The first
# two Q-cosines are 1-D*X/k and
# 1-(D+M)/k*(X-M*X*(X-1)/((theta1+1)*(1+t))), M=theta1-theta2.
# Orthogonality to constants determines E[X] and E[X²]. Thus:
K,D,M,t=sp.symbols("K D M t")
theta=K-D
EX=K/D
EX2=EX+(EX-K/(D+M))*(theta+1)*(1+t)/M
inv_m=sp.factor(1-2*D*EX/K+(D/K)**2*EX2)
assert sp.factor(inv_m-(D*(1+t)+theta*(t*D-M))/(K*(D+M)))==0
print("exact k/m1 - 1 =",sp.factor(K*inv_m-1))
# t is strictly between 1/3 and 1/2, so -1-1/t is rational but not
# integral. It cannot be a local eigenvalue. The centered neighbor
# Gram is therefore nonsingular on 1-perp, forcing m1>=k. The identity
# just verified gives t*D<=M. The theta2 terminal row in turn 16 gives
# c_d<=S*(1+t)/(H*J) with S=S_d, H=g_d, J=1+H-(1-t)*S>0.
#
# For fixed c=c_d, k=D*S-c*H and M=t*D+constant. The c2 formula
# has D-coefficient (S-1-t)*(t²-g3)/(t*(t+g3)), strictly negative.
# Thus c2>=1 bounds D too. Both bounds are exact rational numbers.

def rows(g,D,c):
    S,H,t=sum(g),g[-1],g[1]
    J=1+H-(1-t)*S
    k=D*S-c*H
    M=t*D+(1+t)/(S-1)-c*H*J/(S*(S-1))
    out=[("k",k),("gap2",M)]
    x=F(0)
    for i,(h,j) in enumerate(zip(g,g[1:]),1):
        x+=h
        drift=k-D*x
        var=k+(M+(k-D+1)*(1+t)-2*k)*x+(D-M)*x*x
        out.extend([("c"+str(i),(var-j*drift)/(h*(h+j))),
                    ("b"+str(i),(var+h*drift)/(j*(h+j)))])
    return out

# HNF lattice: (ox,oy) + Z*(u,0) + Z*(v,w).
def restrict(lat,a,b,c):
    m=lcm(a.denominator,b.denominator,c.denominator)
    if m==1: return lat
    A,B,C=int(a*m),int(b*m),int(c*m)
    ox,oy,u,v,w=lat
    aa,bb,rhs=A*u%m,(A*v+B*w)%m,(-C-A*ox-B*oy)%m
    h=gcd(aa,m)
    j=gcd(bb,h)
    if rhs%j: return None
    ly=h//j
    y0=(rhs//j*pow(bb//j,-1,ly))%ly if ly>1 else 0
    lx=m//h
    inv=pow(aa//h,-1,lx) if lx>1 else 0
    x0=(rhs-bb*y0)//h*inv%lx
    step=-(bb*ly//h)*inv%lx
    ox,oy=ox+u*x0+v*y0,oy+w*y0
    u,v,w=u*lx,(u*step+v*ly)%(u*lx),w*ly
    return (ox-(oy//w)*v)%u,oy%w,u,v,w

def ceil(x): return -((-x.numerator)//x.denominator)
def floor(x): return x.numerator//x.denominator
stats=Counter()
largest_c_bound=0
largest_D_bound=0
records=[]
for C in map(int,sp.divisors(U**2*(U+V))):
    low=ceil(C/(U*hi-V))
    high=ceil(C/(U*T-V))-1
    residue=(-C*pow(V,-1,U))%U
    for b in range(low+(residue-low)%U,high+1,U):
        a=(V*b+C)//U
        if gcd(a,b)!=1: continue
        Hnum=A[-1]*a+B[-1]*b
        if Hnum*Hnum>b*(a+b): continue
        stats["strict drop and terminal chord"]+=1
        g=[F(j*a+h*b,b) for j,h in zip(A,B)]
        S,H,t=sum(g),g[-1],g[1]
        J=1+H-(1-t)*S
        assert J>0
        # Input rows depend affinely on the free integers D and c.
        # Most lattices are already empty after just k and gap2.
        def first(D,c):
            return D*S-c*H,t*D+(1+t)/(S-1)-c*H*J/(S*(S-1))
        lat=(0,0,1,0,1)
        for f,fd,fc in zip(first(0,0),first(1,0),first(0,1)):
            lat=restrict(lat,fd-f,fc-f,f)
            if lat is None: break
        if lat is None: continue
        forms={}
        for (tag,f),(_,fd),(_,fc) in zip(rows(g,0,0),rows(g,1,0),rows(g,0,1)):
            forms[tag]=(fd-f,fc-f,f)
            lat=restrict(lat,fd-f,fc-f,f)
            if lat is None: break
        if lat is None: continue
        stats["all affine integrality"]+=1
        ox,oy,u,v,w=lat
        cmax=floor(S*(1+t)/(H*J))
        largest_c_bound=max(largest_c_bound,cmax)
        slope,cslope,const=forms["c2"]
        assert slope==(S-1-t)*(t*t-g[2])/(t*(t+g[2]))<0
        for c in range(1+(oy-1)%w,cmax+1,w):
            stats["lattice c_d in multiplicity range"]+=1
            ub=floor((const+cslope*c-1)/(-slope))
            largest_D_bound=max(largest_D_bound,ub)
            D0=1+(ox+v*((c-oy)//w)-1)%u
            for D in range(D0,ub+1,u):
                stats["positive D and c2>=1"]+=1
                obj={tag:fd*D+fc*c+f for tag,(fd,fc,f) in forms.items()}
                assert all(x.denominator==1 for x in obj.values())
                k=int(obj["k"])
                bs=[k]+[int(obj["b"+str(i)]) for i in range(1,d)]+[0]
                cs=[0]+[int(obj["c"+str(i)]) for i in range(1,d)]+[c]
                if (min(bs[:-1]+cs[1:])<=0 or
                    any(x+y>k for x,y in zip(bs,cs)) or
                    any(x<y for x,y in zip(bs,bs[1:])) or
                    any(x>y for x,y in zip(cs,cs[1:]))): continue
                stats["intersection inequalities"]+=1
                shells=[1]
                for i in range(d):
                    h,r=divmod(shells[-1]*bs[i],cs[i+1])
                    if r: break
                    shells.append(h)
                if len(shells)==d+1:
                    records.append((a,b,D,c,bs[:-1],cs[1:]))
print("d=11, beta=3, all valencies:",dict(stats))
print("largest derived integer c_d bound among 55 lattices:",largest_c_bound)
print("largest D bound among admissible c_d values (0 if none):",largest_D_bound)
print("remaining formal arrays, NOT presumed realized:",records[:5],"count",len(records))
```
