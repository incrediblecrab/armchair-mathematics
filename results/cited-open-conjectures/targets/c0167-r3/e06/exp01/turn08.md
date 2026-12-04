```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter

# Independent large-radius certificate. Cover only x=n/L; all inverse
# radii 0<1/L<=1/K are handled simultaneously. No stored box lists.
M = 1 << 20
def sl(y):
    return Q(isqrt((y*M*M).__floor__()), M)
def su(y):
    a = sl(y)
    return a if a*a == y else a+Q(1,M)

def cover(K):
    z = Q(1,K)
    h0 = su(2*z)
    r0 = 1-h0
    B0 = 4+2*(h0+z)/r0
    # delta/L > r0^2/(4B0), while 2m/L^2 < 2(1+z).
    xmax = (8*(1+z)*B0/r0**2).__ceil__()
    cuts = [Q(2)+Q(j,64) for j in range(129)]
    while cuts[-1] < xmax:
        cuts.append(min(Q(xmax),2*cuts[-1]))
    counts, left = Counter(), []
    for X,Y in zip(cuts,cuts[1:]):
        alpha = Y-2
        # u=(L-t)/L, h bounds |lambda_i|/L for i>=3.
        u = min(h0,z+su(alpha*z))
        r = 1-u
        h = min(h0,z+su(alpha*z))
        w,U = 1+r*r,2*(1+z)
        c,C = w/Y,min(Q(1),U/X)   # interval for mean degree / L
        if c>C:
            counts["mean"]+=1
            continue
        # H^2/L <= min(2,(sqrt(z)+sqrt(alpha))^2) for the tail radius H.
        h2 = min(Q(2),(su(z)+su(alpha))**2)
        B = min(B0,Y,(U+(1+h)*h2)/r)
        p = r*r/(4*B)
        # Second deletion bound: 4B p(p+h)^2 <= r^4 is impossible
        # at p=delta/L. Round the lower endpoint down, never up.
        lo,hi = 0,M
        while hi-lo>1:
            mid=(lo+hi)//2
            y=Q(mid,M)
            if 4*B*y*(y+h)**2<=r**4:
                lo=mid
            else:
                hi=mid
        p=max(p,Q(lo,M))
        if p>C:
            counts["deletion"]+=1
            continue

        # A supporting line to d(1-d)_+^2 for d>=p, evaluated
        # at C. The line has nonpositive slope and is <=0 at d=1.
        s=min(max(Q(0),1-C),p/2)
        v=1-s
        row=v*s*s+s*(s-2*v)*(C-v)
        if X*row > z*(2*(1+h)**2-X*c*c):
            counts["unshifted rows"]+=1
            continue
        if X*row > z*(1+max(z,h))**2*(alpha+2*u):
            counts["shifted rows"]+=1
            continue

        rho=(B+p)/(B+p+2*sl(B*p))
        a=Y*Y*rho/2
        if a<=2*c*c:
            counts["edge charge"]+=1
            continue
        # Dimensionless V=Var(d)/L^2. The spectral measure at the
        # all-ones vector gives V <= (1-c_actual)(c_actual+h).
        W=min((1-c)*(C+h),(B-c)*(C-p))
        d0=max(Q(0),X/2-1-z)
        off=max(Q(0),X/2-C-z,c-Y/2)
        if Y*rho*W <= 2*d0*(c*c+W):
            counts["direct deficit"]+=1
            continue
        if 2*(c*c+W)**2<=a*c*c:
            excess=a*W/(c*c+W)-2*W
        else:
            excess=max(Q(0),Y*su(rho)-2*c)**2/2
        if excess<=off*off+d0*d0:
            counts["compression"]+=1
            continue
        left.append((X,Y))
    return counts,left

for K in (8,12,16,20,24,32,48,65):
    counts,left=cover(K)
    print("L >=",K,"open x intervals:",len(left),
          "open hull:",(str(left[0][0]),str(left[-1][1])) if left else None,
          "exclusions:",dict(counts),flush=True)
```
