```python
from fractions import Fraction as Q
from math import isqrt
import sympy as sp

# Charge each mixed edge directly, without a tunable splitting parameter.
# The same inequality also covers bulk-bulk and exceptional-exceptional edges.
a,b,c = sp.symbols("a b c", positive=True)  # degrees a^2,b^2; center c
u,v = (a*a-c)/a,(b*b-c)/b
assert sp.factor((a*a+b*b)*(u*u+v*v) -
                 c*c*(a+b)**2*(1/a-1/b)**2 - (a*u+b*v)**2) == 0
print("Exact edge-charge remainder: (d_u+d_v-2c)^2")

M=10**9
def dn(x): return Q((x*M).__floor__(),M)
def up(x): return -dn(-x)
def sl(x): return Q(isqrt((x*M*M).__floor__()),M)
def su(x):
    y=sl(x)
    return y if y*y==x else y+Q(1,M)

def cert(K):
    z=Q(1,K)
    h=su(2*z)
    gl=h                    # upper bound on (L-t)/L
    r=1-gl
    U=2+2*z                 # 2m/L^2
    W=1+r*r
    B=4+2*(h+z)/r           # max degree / L
    b=Q(0)                  # mean degree / L, lower bound
    N=None                  # order / L, upper bound
    for _ in range(120):
        last=(b,B,N,gl)
        if N is not None:
            # S=sum_{i>=3}(lambda_i+1)^2; S+(L-t-1)^2 < n-2L-1.
            gl=min(gl,up(z+su(max(0,(N-2)*z))))
        r=1-gl
        W=1+r*r
        p=dn(r*r/(4*B))
        if p<=0: return None
        f=2*(1+h)**2-W*b     # unshifted off-diagonal energy / L^3
        g=f*z/W
        s=(g/p+su((g/p)**2+4*g))/2
        b1=max(b,dn(1-s))
        if N is not None:
            # Shifted matrix C=A+I.  A low row has d_i+1 entries
            # spending at least (L-d_i)^2 each in (C^2-(L+1)C).
            # Its whole Frobenius energy, divided by L^3, is <= F.
            alpha=max(Q(0),N-2)
            F=(1+z+su(alpha*z))**2*(alpha+2*gl)
            g=min(g,F*z/W)
            s=(g/p+su((g/p)**2+4*g))/2
            b1=max(b1,dn(1-s))
        b=b1
        if b:
            N=min(N,up(U/b)) if N is not None else up(U/b)
            B=min(B,N)
        if last==(b,B,N,gl): break
    if not b: return None
    p=dn((1-gl)**2/(4*B))
    # rho=(B+p)/(sqrt(B)+sqrt(p))^2 increases with B/p.
    rho=up((B+p)/(B+p+2*sl(B*p)))
    coeff=up(N*N*rho/(2*b*b))
    return dict(K=K,mean=b,min_degree=p,max_degree=B,order=N,
                relative_gap=gl,rho=rho,variance_coeff=coeff,passes=coeff<=2)

for K in (20,30,40,50,60,80,100,144):
    x=cert(K)
    print("K",K,"coefficient",str(x["variance_coeff"]) if x else "no bound")
lo,hi=3,144
assert cert(hi)["passes"]
while hi-lo>1:
    mid=(hi+lo)//2
    x=cert(mid)
    if x and x["passes"]: hi=mid
    else: lo=mid
print("First passing cutoff:",{k:str(v) for k,v in cert(hi).items()})
```
