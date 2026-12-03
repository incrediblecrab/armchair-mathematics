```python
from fractions import Fraction as F
from itertools import accumulate
from math import gcd, isqrt, lcm
from collections import Counter

# Test whether the 1,424 positive-growing triples from turn 12 lift
# to INTEGRAL intersection arrays at ANY valency. Use the first two
# Q-cosine rows, not just the scalar Leonard recurrence.
#
# Write D=k-theta1, M=theta1-theta2, S_i=sum(g[:i]), t=g2.
# The theta2 row is quadratic in S_i. Its values on shells 0,1,2 give
#   V_i=1-(D+M)/k * [ S_i - M*S_i*(S_i-1)/((theta1+1)*(1+t)) ].
# Applying (7) to both cosine rows gives the first two step moments
#   drift_i = b_i*g_(i+1)-c_i*g_i = k-D*S_i
#   var_i   = b_i*g_(i+1)^2+c_i*g_i^2
#           = k + (M+(theta1+1)*(1+t)-2*k)*S_i + (D-M)*S_i^2.
# At shell d, var_d+g_d*drift_d=0. Put S=S_d, H=g_d,
# J=1+H-(1-t)*S and Z=den(t)*(t*D-M). Then
#   c_d = S*(1+t+(S-1)*Z/den(t))/(H*J),  k=D*S-c_d*H.
# In particular EVERY intersection number is an affine rational
# function of just two INTEGERS D,Z. Test simultaneous integrality
# by exact affine-lattice intersection. No bounds on either integer.

def gaps(d,beta,t):
    g=[F(1),t]
    for _ in range(2,d):
        g.append(beta*g[-1]-g[-2])
    return g

def parameter_rows(g,beta,D,Z):
    d=len(g)
    t=g[1]
    Srow=list(accumulate(g))
    S,H=Srow[-1],g[-1]
    J=1+H-(1-t)*S
    assert J>0
    M=t*D-F(Z,t.denominator)
    cd=S*(1+t+(S-1)*F(Z,t.denominator))/(H*J)
    k=D*S-cd*H
    theta=k-D
    yield "c_d",cd
    yield "k",k
    yield "gap_2",M
    gap_prev,gap_cur=D,M
    for i in range(3,d+1):
        gap_prev,gap_cur=gap_cur,beta*gap_cur-gap_prev
        yield "gap_"+str(i),gap_cur
    for i in range(1,d):
        h,j=g[i-1:i+1]
        x=Srow[i-1]
        drift=k-D*x
        var=k+(M+(theta+1)*(1+t)-2*k)*x+(D-M)*x*x
        yield "c_"+str(i),(var-j*drift)/(h*(h+j))
        yield "b_"+str(i),(var+h*drift)/(j*(h+j))

# Lattice (ox,oy) + Z*(u,0) + Z*(v,w). Intersect with one congruence.
def restrict(lat,a,b,c):
    m=lcm(a.denominator,b.denominator,c.denominator)
    if m==1: return lat
    A,B,C=int(a*m),int(b*m),int(c*m)
    ox,oy,u,v,w=lat
    aa=(A*u)%m
    bb=(A*v+B*w)%m
    rhs=(-C-A*ox-B*oy)%m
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
    ox=(ox-(oy//w)*v)%u
    return ox,oy%w,u,v,w

def lattice_test(g,beta):
    lat=(0,0,1,0,1)
    triples=zip(*(parameter_rows(g,beta,D,Z) for D,Z in [(0,0),(1,0),(0,1)]))
    for (name,c),(n1,ac),(n2,bc) in triples:
        assert name==n1==n2
        lat=restrict(lat,ac-c,bc-c,c)
        if lat is None: return name,None
    return "integral lattice",lat

# Check the affine reconstruction, including the terminal row, on two
# realized Q-first examples with entirely different intersection arrays.
for name,d,beta,t,b,c,eig in [
    ("Higman-Sims double",5,F(3),F(3,7),
     [22,21,16,6,1],[1,6,16,21,22],[22,8,2,-2,-8,-22]),
    ("bilinear forms 6x7 over F2",6,F(5,2),F(1,2),
     [((1<<6)-(1<<i))*((1<<7)-(1<<i)) for i in range(6)],
     [(1<<(i-1))*((1<<i)-1) for i in range(1,7)],
     [((1<<(6-i))-1)*((1<<7)-(1<<i))-((1<<i)-1) for i in range(7)])]:
    g=gaps(d,beta,t)
    D,M=eig[0]-eig[1],eig[1]-eig[2]
    Z=t.denominator*(t*D-M)
    assert Z.denominator==1
    row=dict(parameter_rows(g,beta,D,int(Z)))
    assert [row["k"]]+[row["b_"+str(i)] for i in range(1,d)]==b
    assert [row["c_"+str(i)] for i in range(1,d)]+[row["c_d"]]==c
    tag,L=lattice_test(g,beta)
    assert L is not None
    ox,oy,u,v,w=L
    assert (Z-oy)%w==0 and (D-ox-v*((Z-oy)//w))%u==0
    print(name,"exact array recovered; realized (D,Z) =",D,Z)

cap=2000
stats=Counter()
records=[]
for d in range(11,100):
    if 2*2**(2*d-2)>=3*81*cap**2: break
    for eta in range(2,cap+1):
        den=eta**(2*d-1)
        factor=(eta*eta-1)**4*(eta+1)
        if cap*cap*factor<=den: break
        t=F(1,eta)
        for r in range(1,cap+1):
            Emax=isqrt((r*r*factor-1)//den)
            v=r*(eta*eta+1)
            for p in range(v//eta+1,(v+Emax)//eta+1):
                if gcd(p,r)!=1: continue
                beta=F(p,r)
                g=gaps(d,beta,t)
                n=d-2
                if g[-1]**2>1+t or n*n*g[n]<=(2*n+1)*sum(g[:n]): continue
                tag,lat=lattice_test(g,beta)
                stats[tag]+=1
                if lat is not None:
                    records.append((d,eta,r,p,lat[2].bit_length(),lat[4].bit_length()))
print("first impossible integral constraint, or full congruence survival:",dict(stats))
print("total tested:",sum(stats.values()),"survivors:",len(records))
print("first surviving (d,eta,den(beta),num(beta),basis diagonal bit lengths):",
      sorted(records)[:8])
```
