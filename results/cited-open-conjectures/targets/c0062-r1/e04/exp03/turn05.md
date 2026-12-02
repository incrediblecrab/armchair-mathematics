```python
from collections import defaultdict
from itertools import permutations
import sympy as sp

def multiply(f,g):
    c=defaultdict(int)
    for (a,b,i),x in f.items():
        for (u,v,j),y in g.items():
            c[a+u,b+v,i+j]+=x*y
    return {k:v for k,v in c.items() if v}

def ct(f):
    return {k:v for k,v in f.items() if k[:2]==(0,0)}

roots=list(permutations((1,0,-1)))
H={(0,0,0):1}
L={(a,b,0):1 for a,b,_ in roots}
for a,b,_ in roots:
    for d in (0,1):
        H=multiply(H,{(0,0,0):1,(a,b,d):-1})
HL=multiply(H,L)
K=defaultdict(int,multiply(ct(H),HL))
for k,v in multiply(ct(HL),H).items():
    K[k]-=v
orbits=defaultdict(lambda:defaultdict(int))
for (a,b,d),c in K.items():
    if c:
        orbits[tuple(sorted((-a,-b,a+b),reverse=True))][d]+=c
z=sp.symbols('z')
theta=c1=c2=0
# Common denominator (1-z)(1-z^2) for the quadratic Taylor coefficients.
f2=(1-z)*(1-z**2)
hs=[1,1,0,3,6]
b=[z**i for i in hs]
B1=sum(b)
B2=sum(t*t for t in b)+(1+z)*sum(t*q for i,t in enumerate(b) for q in b[:i])
smallest=(10**6,None)
for (w,u,v),ker in orbits.items():
    poly=sum(c*z**d for d,c in ker.items())
    if not poly:
        continue
    Q=(w*w+u*u+v*v)//2
    M=max(w,-v)
    val=min(d for d,c in ker.items() if c)
    assert 1<=M<=5 and w>=1
    a=[z**(1+i) for i in (-w,0,u,v)]
    A1=sum(a)
    A2=z*sum(t*t for t in a)+(1+z)*sum(t*q for i,t in enumerate(a) for q in a[:i])
    # Durfee moments S_j(w) after multiplying by (z;z)_infty:
    # S_0=1, S_j(w)=S_{j-1}(w)+z^(w+1-j) S_{j-1}(w+1).
    m1=1+z**w
    m2=1+z**w+z**(w-1)+z**(2*w)
    T=poly*z**Q
    theta+=T
    c1+=T*(B1-A1*m1)
    c2+=T*(B2-(1+z)*B1*A1*m1+(A2+(1-z**2)*z**(1-w))*m2)

    # Certify the remainder after y^2, y=z^s, for all s>=12.
    # A valid pattern has p+M<=s. Linear tail indices are >=s+1-p-M;
    # every factor of grade e has z-order >=e*(s+1-p-M).
    # If p>=8 this gives offset above 3s at least
    # Q+3-3M+p(p+w-3) >= 3-15+8*(8-2)>0.
    # For excluded p (p+M>s), the same bound holds for every Taylor
    # term of grade e<=2 by setting s=p+M-1 in order-3s.
    # Since s>=12 and M<=5, excluded p are always >=8.
    for p in range(8):
        s0=max(12,p+M)
        l=sorted([1+t-p+j for t in (-w,0,u,v) for j in range(3)]
                 + hs*3)
        q=1-w-2*p
        # A dropped product contains three linear factors, a quadratic
        # and a linear, one cubic, or two quadratics. All individual
        # factors have positive z-order on valid patterns.
        offset=val+Q+p*(p+w)+min(sum(l[:3]),l[0]+q,1,s0+2*q)
        if offset<smallest[0]:
            smallest=(offset,((w,u,v),p,s0))
C1=sp.factor(sp.cancel(c1/(theta*(1-z))))
C2=sp.factor(sp.cancel(c2/(theta*f2)))
print("coefficients of y,y^2 in reversed A/[3s]!:",C1,C2,flush=True)
print("least certified cubic order minus 3s before division by theta,"
      " small p:",smallest,flush=True)
assert sp.Poly(theta.expand(),z).nth(0)==0 and sp.Poly(theta.expand(),z).nth(1)==36
# Express the quadratic contribution as a polynomial over (1-z^2)^2.
U=sp.factor(sp.cancel(C2*(1-z**2)**2))
print("(1-z^2)^2*C2 =",U,flush=True)
if sp.denom(U)==1:
    P=sp.Poly(U,z)
    a=[0]*(P.degree()+12)
    for i in range(len(a)):
        a[i]=int(P.nth(i))+(2*a[i-2] if i>=2 else 0)-(a[i-4] if i>=4 else 0)
    print("C2 initial coefficients:",a[:16],
          "eventual two-step increments:",[a[-2]-a[-4],a[-1]-a[-3]],
          "minimum in computed prefix:",min(a),flush=True)
```
