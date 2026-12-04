```python
# Independent check using -Δp = tr(Du Du), -Δp_t = 2 tr(Du Du_t).
# No irregular-harmonic Hessian table is used. Work in Q[r,r^-1,mu].
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, prod

class L(dict):
    def __add__(a,b):
        d=dict(a)
        for k,v in lift(b).items(): d[k]=d.get(k,0)+v
        return L({k:v for k,v in d.items() if v})
    __radd__=__add__
    def __neg__(a): return L({k:-v for k,v in a.items()})
    def __sub__(a,b): return a+(-lift(b))
    def __rsub__(a,b): return lift(b)+(-a)
    def __mul__(a,b):
        d={}
        for (i,j),v in a.items():
            for (n,m),w in lift(b).items():
                k=(i+n,j+m)
                d[k]=d.get(k,0)+v*w
        return L({k:v for k,v in d.items() if v})
    __rmul__=__mul__
    def __pow__(a,n):
        assert n>=0
        return a**(n-1)*a if n else lift(1)
    def D(a): return L({(i,j):i*v for (i,j),v in a.items() if i})
    def dm(a): return L({(i,j-1):j*v for (i,j),v in a.items() if j})

def mon(i,j=0,c=1): return L({(i,j):F(c)}) if c else L()
def lift(x): return x if isinstance(x,L) else mon(0,0,x)
r,m=mon(1),mon(0,1)
S=1-m*m
@lru_cache(None)
def P(j):
    if j<2: return lift(1) if not j else m
    return F(1,j)*((2*j-1)*m*P(j-1)-(j-1)*P(j-2))

def modes(f):
    out={}
    for (n,j),c in f.items():
        for l in range(j%2,j+1,2):
            h=F((2*l+1)*factorial(j),
                prod(range(j-l,0,-2))*prod(range(j+l+1,0,-2)))
            d=out.setdefault(l,{})
            d[n]=d.get(n,0)+h*c
    out={l:{n:c for n,c in d.items() if c} for l,d in out.items()}
    out={l:d for l,d in out.items() if d}
    assert sum((mon(n,0,c)*P(l) for l,d in out.items() for n,c in d.items()),L())==f
    return out

# Vector representation (A,sin(theta)*B,sin(theta)*C). G represents
# r Du, with a factor sin(theta) suppressed in radial-angular entries.
def G(u):
    a,b,c=u
    return [[a.D(),-a.dm()-b,-c],
            [b.D(),a+m*b-S*b.dm(),-m*c],
            [c.D(),m*c-S*c.dm(),a+m*b]]
def trace(u,w):
    g,k=G(u),G(w)
    return mon(-2)*sum(g[i][j]*k[j][i]*(S if (i==0)!=(j==0) else 1)
                       for i in range(3) for j in range(3))
def conv(u):
    a,b,c=u
    g=G(u)
    return [mon(-1)*(g[i][0]*a+(S if not i else 1)*(g[i][1]*b+g[i][2]*c))
            for i in range(3)]
def velocity(f,swirl):
    h=F(1,6)*(2*f+f.D())
    return [f*P(2),-h*P(2).dm(),swirl]
def divfree(u):
    g=G(u)
    return not sum(g[i][i] for i in range(3))

def pressure_on_collar(src,core):
    # For the actuator impose regular extension inward and decaying extension
    # outward. For the calibrated core impose p=Q, p_r=Q_r at radius 1.
    result=L()
    for l,t in src.items():
        part={}
        for n,v in t.items():
            q=n+2
            den=q*(q+1)-l*(l+1)
            assert den
            part[q]=-v/den
        if core:
            v={0:F(1,12),2:F(-13,12)}.get(l,0)
            a=v-sum(part.values())
            b=2*v-sum(q*c for q,c in part.items())
            reg=(b+(l+1)*a)/(2*l+1)
            irr=(l*a-b)/(2*l+1)
        else:
            irr=sum((q-l)*c for q,c in part.items())/(2*l+1)
            reg=-sum((q+l+1)*c*F(2)**q for q,c in part.items())/((2*l+1)*2**l)
        result+=P(l)*(mon(l,0,reg)+mon(-l-1,0,irr)+sum(mon(q,0,c) for q,c in part.items()))
    return result

def harmonic_row(src,l):
    ans=F(0)
    for n,c in src.get(l,{}).items():
        k=n+2-l
        assert k
        ans+=c*(F(2)**k-1)/(k*(2*l+1))
    return ans

seed=r**13*(r-1)**6*(2-r)**6
f=seed
for c in (-12,-8,1): f=f.D()+c*f
y=r-1
collar=mon(-13)*(2-r)**4*(1+18*y+157*y**2+888*y**3)
for core,u in [(False,velocity(f,L())),(True,velocity(collar,collar))]:
    assert divfree(u)
    src=modes(trace(u,u))
    p=pressure_on_collar(src,core)
    a,b,c=conv(u)
    w=[-a-mon(-1)*p.D(),-b+mon(-1)*p.dm(),-c]
    assert divfree(w)
    rate=modes(2*trace(u,w))
    print("core" if core else "actuator", "all source modes",sorted(src),sorted(rate))
    print("initial residual", [harmonic_row(src,l)+(F(13,12) if core and l==2 else 0)
                               for l in (2,4)])
    print("rate residual", [harmonic_row(rate,l)+(F(13,6) if core and l==2 else 0)
                              for l in (2,4,6)])
    if not core:
        for j in (2,4):
            for d in (j,-j-1):
                z=mon(d-1)
                remote=[-d*z*P(j),z*P(j).dm(),L()]
                rr=modes(2*trace(u,remote))
                assert all(harmonic_row(rr,l)==0 for l in rr if l)
        print("all remote-pressure rate rows vanish")
```
