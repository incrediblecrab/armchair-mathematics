```python
from fractions import Fraction as F
from math import gcd, prod
from functools import lru_cache

p, M = 13, 169
curves = [((-200,-75,-24), (0,600), 12),
          ((196,441,900), (1764,42336), 20)]

def val(x,l):
    if not x: return 10**6
    v=0
    while x%l==0:
        v+=1
        x//=l
    return v

def invariants(roots):
    A=-sum(roots)
    B=sum(roots[i]*roots[j] for i in range(3) for j in range(i))
    C=-prod(roots)
    return 4*A,2*B,4*C,4*A*C-B*B

def corrections(roots,x):
    b2,b4,b6,b8=invariants(roots)
    a,b=x,1
    eps=[]
    # Once the primitive denominator is even, delta1 is odd and
    # delta2 is even, so all subsequent epsilons are zero.
    while b%2:
        c=a**4-b4*a*a*b*b-2*b6*a*b**3-b8*b**4
        d=4*a**3*b+b2*a*a*b*b+2*b4*a*b**3+b6*b**4
        g=gcd(c,d)
        eps.append(val(g,2))
        a,b=c//g,d//g
        assert len(eps)<=5
    mu={2:sum(F(e,4**(j+1)) for j,e in enumerate(eps))}
    for l in [3,5,7,11,17]:
        pairs=[(e,val(e-f,l)) for i,e in enumerate(roots) for f in roots[i+1:]
               if (e-f)%l==0]
        if pairs:
            (e,m),=pairs
            r=min(val(x-e,l),m)
            mu[l]=F(r*(2*m-r),2*m)
    print("marked point: dyadic epsilons, nonzero away corrections",
          eps, {l:str(h) for l,h in mu.items() if h})
    return mu

def logdigit(z):
    # log_13(z)/13 mod 13 for a 13-adic unit.
    assert z%p
    return ((pow(z%M,p-1,M)-1)//p)*pow(p-1,-1,p)%p

def modf(q,mod):
    q=F(q)
    return q.numerator*pow(q.denominator,-1,mod)%mod

def local(roots,x,y,n):
    b2,b4,b6,b8=invariants(roots)
    assert (y*y-prod(x-e for e in roots))%M==0 and y%p
    inv2y=pow(2*y,-1,M)
    @lru_cache(None)
    def D(k):
        if k==0: return 0
        if k==1: return 1
        if k==2: return 2*y%M
        if k==3: return (3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8)%M
        if k==4:
            return (2*y*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+10*b8*x*x
                         +(b2*b8-b4*b6)*x+b4*b8-b6*b6))%M
        j=k//2
        if k%2: return (D(j+2)*D(j)**3-D(j-1)*D(j+1)**3)%M
        return (D(j)*inv2y*(D(j+2)*D(j-1)**2-D(j-2)*D(j+1)**2))%M
    phi=(x*D(n)**2-D(n-1)*D(n+1))%M
    omega=((D(n+2)*D(n-1)**2-D(n-2)*D(n+1)**2)*pow(4*y,-1,M))%M
    assert D(n)%p==0 and phi%p and omega%p
    t=-phi*D(n)*pow(omega,-1,M)%M
    # L=log_E(nQ)/n. For the local p-height use a sigma normalized
    # by sigma(t)=t+O(t^3) with integral low coefficients. Then
    # h_p(nQ)=log_p(x(nQ)) mod p^2 and h_p(Q)=log_p(phi_n)/n^2.
    return (t//p*pow(n,-1,p)%p, logdigit(phi)*pow(n*n,-1,p)%p)

alpha=[]
base=[]
for roots,(x,y),n in curves:
    mu=corrections(roots,x)
    L,H=local(roots,x,y,n)
    globalH=(H-sum(modf(m,p)*logdigit(l) for l,m in mu.items()))%p
    assert L
    alpha.append(globalH*pow(L*L,-1,p)%p)
    base.append((L,H))
    print("marked L/13, local h/13, global h/13, 13*h/L^2 (mod 13):",
          L,H,globalH,alpha[-1])

rows=[]
for u in range(p):
    s=5+p*u
    rad=prod(z-s*s for z in (49,100,225))
    y,=[i for i in range(600%p,M,p) if (i*i-rad)%M==0]
    pts=[((25-s*s)%M,y),(44100*pow(s*s,-1,M)%M,8820*y*pow(s**3,-1,M)%M)]
    LH=[local(c[0],x,w,c[2]) for c,(x,w) in zip(curves,pts)]
    rho=(-2*logdigit(s*pow(5,-1,M))+
         sum(sign*(H-H0-a*(L*L-L0*L0))
             for sign,(L,H),(L0,H0),a in zip([1,-1],LH,base,alpha)))%p
    coeff=tuple(L*pow(L0,-1,p)%p for (L,H),(L0,H0) in zip(LH,base))
    rows.append((u,rho,coeff))
b=(rows[1][1]+rows[-1][1])*pow(2,-1,p)%p
a=(rows[1][1]-b)%p
assert all(rho==(a*u+b*u*u)%p for u,rho,_ in rows)
print("centered rho(5+13u)/13 mod 13: linear, quadratic coefficients",a,b)
print("(u, rho/13, two MW coefficients relative to marked points) mod 13:",rows)
print("zero classes on +600 sheet:",[r for r in rows if r[1]==0])
```
