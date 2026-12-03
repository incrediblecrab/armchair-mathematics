```python
from itertools import product
from math import comb
from fractions import Fraction as F
import sympy as S

# p is the probability of a negative input; G(p)=(1-Q(1-2p))/2.
# Its derivative equals Q'(1-2p).
def coeff(e,h,s,r):
    A=(1-2*e)*s
    H=(2*h-1)*r
    return (e,A,3*(h-e)-2*A-H,A+H-2*(h-e))

def layers(c,n):
    if any(c[j] for j in range(n+1,4)):
        return None
    return [sum(c[j]*comb(n-j,k-j) for j in range(min(3,k)+1))
            for k in range(n+1)]

def layer_ok(c,n):
    L=layers(c,n)
    return L is not None and all(0<=z<=comb(n,k) for k,z in enumerate(L))

# Restrict to the sensitive coordinates at one endpoint. The opposite value
# and opposite sensitivity of that restriction may be anything permitted.
def sens_ok(s):
    return any(layer_ok(coeff(0,h,s,r),s) for h in range(2) for r in range(s+1))

allowed=[s for s in range(13) if sens_ok(s)]
x=S.symbols('x')
maps={}
for e,h,s,r in product(range(2),range(2),allowed,allowed):
    c=coeff(e,h,s,r)
    if layer_ok(c,12):
        maps[(e,h,s,r)]=c

def evalI(c,l,u):
    a=b=F(0)
    for k in reversed(c):
        v=(a*l,a*u,b*l,b*u)
        a,b=min(v)+k,max(v)+k
    return a,b

def amplifying(c):
    p=S.Poly(sum(v*x**i for i,v in enumerate(c))-x,x)
    if p.is_zero: return []
    d=c[1],2*c[2],3*c[3]
    D=S.Poly(sum(v*x**i for i,v in enumerate(d))**2-3,x)
    # Remove all threshold-equality roots before isolation.
    p=p.sqf_part()
    p=p.exquo(p.gcd(D))
    out=[]
    for (a,b),m in p.intervals(eps=S.Rational(1,10**8)):
        if b<=0 or a>=1: continue
        l,u=F(a),F(b)
        v,w=evalI(d,l,u)
        if v>0 and v*v>3 or w<0 and w*w>3:
            out.append((str(l),str(u),round(float((v+w)/2),6)))
        else:
            assert max(v*v,w*w)<3,(c,l,u,v,w)
    return out

hits={k:res for k,c in maps.items() if (res:=amplifying(c))}
print("possible endpoint sensitivities from sensitive restrictions:",allowed)
print("remaining maps:",len(maps),"single-map hits:",len(hits))
for k,v in hits.items():
    print(k,maps[k],v)
```
