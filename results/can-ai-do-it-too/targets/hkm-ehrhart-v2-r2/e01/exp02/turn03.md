```python
from fractions import Fraction as Q
from math import comb, factorial

def rotated_ehrhart(d, r):
    # For one oriented missing edge, the excluded cap at dilation s has
    # sum_{q>=0} H_cross[d-1](s-1-2q) points (negative radii count as zero).
    # Its series is t*HS_cross[d-1](t)/(1-t*t). The 2r caps are disjoint.
    # Thus h*[k] is the type-A coefficient minus 2r*binom(d-2,k-1).
    # Compute D*H((Y-1)/2) in the paper's binomial basis, without recurrences.
    D = 2**d * factorial(d)
    B = [0]*(d+1)
    for k in range(d+1):
        h = comb(d,k)**2 - (2*r*comb(d-2,k-1) if 1 <= k < d else 0)
        p = [1]
        for j in range(1,d+1):
            t = 2*j-2*k-1
            p = [a+t*b for a,b in zip([0]+p, p+[0])]
        B = [a+h*b for a,b in zip(B,p)]
    assert sum(B) == D
    assert sum(b*3**j for j,b in enumerate(B)) == D*(1+d*(d+1)-2*r)
    assert all(B[j] == 0 for j in range((d+1)%2,d+1,2))
    # Substitute Y=2ix and multiply by i^(-d).
    return [b*2**j*(-1)**((d-j)//2) for j,b in enumerate(B)], D

def jet(poly, x):
    coeff, D = poly
    v = dv = Q(0)
    for c in reversed(coeff):
        dv, v = dv*x+v, v*x+c
    return v/D, dv/D

F, G = rotated_ehrhart(50,19), rotated_ehrhart(49,18)
for scale in (Q(1), Q(1,2)):
    # x=1 for the line parameterization s=-1/2+i*scale*x.
    f, df = jet(F, scale)
    g, dg = jet(G, scale)
    df, dg = scale*df, scale*dg
    W = df*g-f*dg
    print("scale =", scale)
    print("floor(10^6 * [f, df, g, dg]) =", [10**6*z//1 for z in (f,df,g,dg)])
    print("floor(2048*W) =", 2048*W//1, "; exact W =", W)
```
