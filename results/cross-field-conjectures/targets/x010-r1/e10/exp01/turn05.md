```python
from fractions import Fraction as F
from collections import Counter
from math import isqrt
from random import Random
import sympy as S

# Test a stronger explanation: once the four extreme corners satisfy
# their inward-cone inequalities, both endpoints of the moment-only
# interval are kinetically feasible. A singleton hub may require one
# additional leaf cut on the opposite rail.
r,c,z=S.symbols("r c z")
def fg(k,z,r):
    if k==1:
        return ((3-r)*z+2*r-3)/2, ((1-r)*z+2*r-1)/2
    return ((3*r-1)*z+1-2*r)/2, (3*(r-1)*z+3-2*r)/2
def D(k,z,y,r):
    f,g=fg(k,z,r)
    return 2*(y*f-z*g)
for k,mean in [(1,4-3*c),(3,(4-c)/3)]:
    poly=S.Poly(D(k,z,c,r),z)
    a,b,d=poly.all_coeffs()
    assert S.factor(a*mean+b+d*(2-1/c))==0
    axes=(1,2) if k==1 else (S.Rational(2,3),1)
    print("singleton opposite-rail residual",k,
          "coefficients",list(map(S.factor,(a,b,d))),
          "axis values",[S.factor(poly.eval(v)) for v in axes])

def invariant(E,r):
    l,h,L,H=E
    return (fg(1,h,r)[1]>=0 and fg(3,L,r)[1]>=0 and
            D(1,l,L,r)<=0 and D(3,L,l,r)<=0 and
            D(1,h,H,r)>=0 and D(3,H,h,r)>=0)

def static(E):
    l,h,L,H=E
    lo=max(F(0),(l-1)/3,1-H)
    hi=min(F(1,3),(h-1)/3,1-L)
    b=(l+h-1)/(l*h)+(L+H-1)/(L*H)-2
    k=1/(L*H)-3/(l*h)
    if k>0:lo=max(lo,-b/k)
    if k<0:hi=min(hi,-b/k)
    if lo>hi or (not k and b<0):return None
    return lo,hi

def chord(l,h,m):
    assert l<=m<=h
    if l==h:return {l:F(1)}
    return {l:(h-m)/(h-l),h:(m-l)/(h-l)}

def moment_law(E,A):
    l,h,L,H=E
    laws=[]
    for box in [(max(l,F(1)),min(h,F(2)),max(L,F(2,3)),min(H,F(1))),E]:
        a,b,d,e=box
        mu=[chord(a,b,1+3*A),chord(d,e,1-A)]
        laws.append({(k,t):w/(2*t) for k,law in zip((1,3),mu) for t,w in law.items()})
    p,q=laws
    mp,mq=sum(p.values()),sum(q.values())
    assert mp<=1<=mq
    w=(1-mp)/(mq-mp) if mq!=mp else F(0)
    out={i:(1-w)*p.get(i,0)+w*q.get(i,0) for i in p.keys()|q.keys()}
    return {i:v for i,v in out.items() if v}

def route(p,r,A):
    # Increasing coupling of the prescribed stJ marginals; then route
    # residual tangential loads on consecutive sites. Verify (2.1).
    rails=[sorted(i for i in p if i[0]==k) for k in (1,3)]
    rem={i:p[i]*i[1]*fg(*i,r)[1] for i in p}
    assert min(rem.values())>=0
    assert sum(rem[i] for i in rails[0])==sum(rem[i] for i in rails[1])
    tang={i:p[i]*fg(*i,r)[0] for i in p}; J={}
    for i in rails[0]:
        for j in rails[1]:
            pi=min(rem[i],rem[j])
            if not pi:continue
            rem[i]-=pi;rem[j]-=pi
            v=pi/(i[1]*j[1]);J[i,j]=v
            tang[i]-=i[1]*v;tang[j]-=j[1]*v
    assert not any(rem.values())
    for row in rails:
        assert sum(tang[i] for i in row)==0
        tail=F(0)
        for j,i in zip(row[:0:-1],row[-2::-1]):
            tail+=tang[j]
            assert tail>=0, (p,r,A,row,tang)
            if tail:J[i,j]=tail/(j[1]-i[1])
    X={i:(i[1]-1,i[0]*i[1]-2) for i in p}
    assert min(p.values())>0 and sum(p.values())==1
    assert [sum(p[i]*X[i][j]**2 for i in p) for j in (0,1)]==[A,1-3*A]
    for i,(u,v) in X.items():
        for j,load in [(0,u),(1,r*v)]:
            assert sum(w*(X[i][j]-X[b if a==i else a][j])
                       for (a,b),w in J.items() if i in (a,b))==p[i]*load
    return J

def rational_root(a,b,c,high):
    dis=b*b-4*a*c
    assert dis>0
    s,t=isqrt(dis.numerator),isqrt(dis.denominator)
    if s*s!=dis.numerator or t*t!=dis.denominator:return None
    roots=[(-b+sg*F(s,t))/(2*a) for sg in (-1,1)]
    return (max if high else min)(roots)

def construct(E,r,A):
    l,h,L,H=E
    m,n=1+3*A,1-A
    sec=(l+h-m)/(l*h)+(L+H-n)/(L*H)
    tag="four corners"
    if A in (0,F(1,3)):
        tag="axis"
    elif sec!=2:
        assert m in (l,h) or n in (L,H)
        tag="singleton, no trim"
        if m in (l,h) and H>1 and D(3,H,m,r)<0:
            assert m==l and D(3,L,m,r)<=0
            H=rational_root(-3*(r-1),(3*r-1)*m+2*r-3,(1-2*r)*m,True)
            if H is None:return "irrational upper trim",None,None
            tag="singleton, upper trim"
        elif n in (L,H) and l<1 and D(1,l,n,r)>0:
            assert n==H and D(1,h,n,r)>=0
            l=rational_root(r-1,(3-r)*n-(2*r-1),(2*r-3)*n,False)
            if l is None:return "irrational lower trim",None,None
            tag="singleton, lower trim"
    p=moment_law((l,h,L,H),A)
    J=route(p,r,A)
    return tag,p,J

# Plant rational trim roots to exercise both signs, rather than trusting
# that a random rational polygon will also have a rational quadratic root.
examples=[((F(37,26),F(2),F(2,3),F(2)),F(8)),
          ((F(2,3),F(2),F(2,3),F(117,148)),F(8))]
rng=Random(92173)
cases=examples.copy()
for _ in range(10000):
    a,b=sorted(rng.sample(range(1,81),2))
    d,e=sorted(rng.sample(range(1,49),2))
    E=tuple(F(v,24) for v in (a,b,d,e))
    rr=rng.choice(list(map(F,["9/8","3/2","2","3","4","8","16","50"])))
    cases.append((E,rr))
stats=Counter()
for idx,(E,rr) in enumerate(cases):
    l,h,L,H=E
    if not (1/l+1/L>2>1/h+1/H and invariant(E,rr)):continue
    ab=static(E)
    if ab is None:
        stats["moment interval empty"]+=1
        continue
    for A in sorted(set(ab)):
        tag,p,J=construct(E,rr,A)
        stats[tag]+=1
        if idx<2 and "trim" in tag and p:
            print("planted",idx,"A",A,tag,
                  "p",[(k,str(t),str(v)) for (k,t),v in p.items()],
                  "J",[(str(i),str(j),str(v)) for (i,j),v in J.items()])
print("exact endpoint checks; irrational trims counted separately:",dict(stats))
```
