```python
import sympy as s
from functools import lru_cache
from math import comb

r,w,t,d,x,y=s.symbols('r w t d x y')
Q=s.Rational
z=Q(1,3); g=Q(2,3); G=1-g*g
can=s.cancel

# Certify all nine cases together on r>=16, 2/3 <= r(w-z) <= 5/6.
# Numerator/denominator factors are checked by exact Bernstein coefficients.
@lru_cache(None)
def polysign(f):
    poly=s.Poly(f,r,w)
    m=max(i for (i,j),c in poly.terms())
    # Multiply by t^m, t=1/r; x=16t, d=(4+y)/6, w=z+dt.
    p=s.Poly(sum(c*(x/16)**(m-i)*(z+(4+y)*x/96)**j
                 for (i,j),c in poly.terms()),x,y)
    a,b=p.degree_list()
    coeff=[[sum(c*Q(comb(k,i),comb(a,i))*Q(comb(l,j),comb(b,j))
                for (i,j),c in p.terms() if i<=k and j<=l)
            for l in range(b+1)] for k in range(a+1)]
    for sign in (-1,1):
        # x>0, including x=1; each y endpoint is also covered.
        if (all(sign*v>=0 for row in coeff for v in row)
                and sign*coeff[-1][0]>0 and sign*coeff[-1][-1]>0):
            return sign
    raise AssertionError(('Bernstein sign not certified',f,coeff))

def sign(expr):
    n,b=can(expr).as_numer_denom()
    if n==0: return 0
    ans=1
    for part in (n,b):
        lead,fac=s.factor_list(part,r,w)
        ans*=s.sign(lead)
        for f,e in fac:
            ans*=polysign(f)**e
    return ans

X={'a':(-1,-g),'b':(w,-1),'c':(1,-g),'d':(1,g),'e':(z,1),'f':(-1,g)}
D=r*(1-w)-1
U=2-g*g-w*w; V=2-g*g-z*z
m=(D+1)*(1+w); n=-(D-1)*(1+z)
det=can(m*V-n*U)
pb=can((V-n*G)/det); pe=can((m*G-U)/det)
def masspair(side):
    b1=1+side*w; e1=1+side*z
    total=(1-b1*pb-e1*pe)/2
    vertical=(b1*pb-e1*pe)/2
    return [can((total+i*vertical/g)/2) for i in (-1,1)]
pc,pd=masspair(1); pa,pf=masspair(-1)
p=dict(a=pa,b=pb,c=pc,d=pd,e=pe,f=pf)
J={}
J['ef']=can((2*z+r*(w-z))*pe/(2*(1+z)+(w-z)*(1-g)))
J['be']=can((r*pe-(1-g)*J['ef'])/2)
J['ab']=can(pa/(1+w))
J['bf']=can((pf-(1+z)*J['ef'])/(1+w))
J['bc']=can(pc/(1-w)); J['bd']=can(pd/(1-w))
J['af']=can((r*g*pa+(1-g)*J['ab'])/(2*g))
J['cd']=can((r*g*pc+(1-g)*J['bc'])/(2*g))
assert not can(sum(p.values())-1)
for a,(u,v) in X.items():
    for i,load in enumerate((u,r*v)):
        assert not can(sum(j*(X[a][i]-X[edge.replace(a,'')][i])
                           for edge,j in J.items() if a in edge)-p[a]*load)
A,B=[can(sum(p[a]*X[a][i]**2 for a in X)) for i in (0,1)]
assert not can(A-B)
print('Symbolic primal identities passed; common capacity as function of (r,w):',s.factor(A),flush=True)

# The upper field is rigid on either side of the chord from b to mid(de).
h=can(G*(w*w-z*z)/((1-w*w)*(1+z)*(r*(2-z-w)-2)))
q=can(G/(1-w*w)-r*h)
tr=-h*(r-1+r*w); tl=h*(r-1-r*w)
def R(u,v): return q*u*u+v*v+h*u+tr*v*(u-1)
def L(u,v): return q*u*u+v*v-h*u+tl*v*(u+1)
C=q+g*g+h
assert not can(C-(1+q)*A)
assert all(not can(C-L(*X[i])) for i in 'abef')
assert all(not can(C-R(*X[i])) for i in 'bcd')
u,v=s.symbols('u v')
assert not can(L(u,v)-R(u,v)-2*h*((r-1)*u*v-r*w*v-u))
mid=((1+z)/2,(1+g)/2)
def side(a):
    u,v=X[a]
    return (mid[0]-w)*(v+1)-(mid[1]+1)*(u-w)
checks={'det':det,**p,**J,'hinge':h,'weight':q,
        'HessL':4*q-tl*tl,'HessR':4*q-tr*tr,
        'gapL':C-L(*mid),'gapR':C-R(*mid),
        **{'side'+a:side(a)*(1 if a in 'aef' else -1) for a in 'aefcd'}}
for name,value in checks.items():
    assert sign(value)==1,name
print('Uniform strict sign certificates:',','.join(checks),flush=True)
# For the prescribed w, d=2r/[3(r-2)]+k/r. Verify both interval endpoints uniformly.
for expr in [2*r/(3*(r-2))-1/r-Q(2,3),Q(5,6)-2*r/(3*(r-2))-1/r]:
    assert sign(expr)==1
print('Contains the full collision band |k|<=1 for every r>=16.')
sub={r:16,w:Q(8,21)}
print('Collision primal, masses a..f:',[s.factor(p[i].subs(sub)) for i in 'abcdef'])
print('Collision cables:',[(i,s.factor(j.subs(sub))) for i,j in J.items()])
```
