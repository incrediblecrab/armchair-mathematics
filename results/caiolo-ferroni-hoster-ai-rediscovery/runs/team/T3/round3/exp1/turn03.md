```python
from functools import cache
from math import comb, factorial
import sympy as sp

m = sp.Symbol("m")
X = sp.Poly(m, m, domain=sp.ZZ)

@cache
def gaussian(q,d,e):
    if not 0 <= e <= d:
        return 0
    if e in (0,d):
        return 1
    return gaussian(q,d-1,e-1) + q**e*gaussian(q,d-1,e)

def gamma(q,M,ell):
    types = sorted((d+f+j,d,h,f,j)
                   for d in range(6) for h in range(1+(d>=2))
                   for f in range(min(M,5-d)+1)
                   for j in range(min(2,5-d-f)+1))
    flags = []
    for r,d,h,f,j in types+[(6,6,1,M,2)]:
        row = [1]+[0]*31
        for (s,e,g,b,v), prev in zip(types,flags):
            if not (0<s<r and e<=d and b<=f and v<=j):
                continue
            through = gaussian(q,d-1,e-1) if h and e else 0
            geo = through if g else gaussian(q,d,e)-through
            n = geo*comb(f,b)*(ell if (j,v)==(2,1) else 1)
            bit = 1 << (s-1)
            for mask in range(bit):
                row[mask|bit] += n*prev[mask]
        flags.append(row)
    for i in range(5):
        for mask in range(32):
            if mask & (1<<i):
                row[mask] -= row[mask^(1<<i)]
    return tuple(sum(row[31^S] for S in range(16)
                     if not (S & (S<<1)) and S.bit_count()==j)
                 for j in range(3))

def scaled_newton(values):
    scale = factorial(len(values)-1)
    polys = [X.zero]*3
    basis = X.one
    for i in range(len(values)):
        polys = [p + basis.mul_ground(z*(scale//factorial(i)))
                 for p,z in zip(polys,values[0])]
        basis *= X-i
        values = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(values,values[1:])]
    return polys

def horner(coeffs,x):
    val = 0
    for c in coeffs:
        val = val*x+c
    return val

def bisect(lo,hi,pred):
    assert not pred(lo) and pred(hi)
    while hi-lo>1:
        mid=(hi+lo)//2
        if pred(mid):
            hi=mid
        else:
            lo=mid
    return lo,hi

for q in (11,31,127):
    base = [gamma(q,i,2) for i in range(6)]
    slope = [tuple(y-x for x,y in zip(base[i],gamma(q,i,3))) for i in range(5)]
    a,b,c = scaled_newton(base)       # 120 times intercept
    u,v,w = scaled_newton(slope)      # 24 times slope
    D0,L,A = b*b-4*a*c, 2*b*v-4*(a*w+c*u), v*v-4*u*w
    C = L*L-4*A*D0                   # 2880^2 times L_true^2-4*A_true*D0_true
    print("q =",q,flush=True)
    for name,p,scale in (("D0",D0,14400),("L",L,2880),("A",A,576)):
        assert all(z>0 for z in p.all_coeffs())
        print(name,"degree",p.degree(),"minimum power coefficient",
              sp.Rational(min(p.all_coeffs()),scale),"constant",sp.Rational(p.TC(),scale))
    assert all(z>0 for p in (a,b,c,u,v,w) for z in p.all_coeffs())
    coeff = list(map(int,C.all_coeffs()))
    assert len(coeff)==17 and coeff[0]<0<coeff[1] and max(coeff[2:])<0
    # Descartes: at most two positive roots. Find sign-changing unit
    # intervals by locating the peak of C(m)/m^15 on m>0.
    deriv = list(map(int,(X*C.diff()-15*C).all_coeffs()))
    hi=1
    while horner(deriv,hi)>0:
        hi*=2
    near=bisect(0,hi,lambda n: horner(deriv,n)<=0)
    peak=next(n for n in near if horner(coeff,n)>0)
    hi=2*peak
    while horner(coeff,hi)>0:
        hi*=2
    intervals=[bisect(0,peak,lambda n: horner(coeff,n)>=0),
               bisect(peak,hi,lambda n: horner(coeff,n)<=0)]
    for i,j in intervals:
        assert horner(coeff,i)*horner(coeff,j)<0
    print("C has exactly two positive roots, isolated in",intervals,flush=True)
    if q==11:
        g=gamma(q,0,3)
        H=[sum(g[j]*comb(5-2*j,i-j) for j in range(3) if 0<=i-j<=5-2*j)
           for i in range(6)]
        print("m=0 ell=3: gamma",g,"H* ascending",H,"D",g[1]**2-4*g[0]*g[2])
```
