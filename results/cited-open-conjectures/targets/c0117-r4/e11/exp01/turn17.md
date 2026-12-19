```python
from fractions import Fraction as F
from math import comb, factorial, isqrt, prod
import sympy as sp

# Can the worst endpoint itself become positive on EVERY fixed linear
# size/width ray? Put j=k-1, s=j+r. The lower endpoint is (j,mu) in
# ROW coordinates; |mu|=r. Relative to size-r Plancherel measure its
# weight is W_j(mu)^2, where W_j=prod_i(1-mu_i/(j+i)), i starting at 1.
# Outside mu_1<=j its weight is zero. On its support,
# 1+X = (s+1)/(j+1) prod_i(1+mu_i/((j+i-mu_i)*(j+i+1))).
#
# On the good event mu_1,length(mu)<=w, bound the product below by
# 1+sum and above by 1/(1-sum). This controls X to the crucial 1/j
# correction: the coefficient of X in the hook score is of order -j.
def xbounds(j,r,w):
    s=j+r
    low=F(r,(j+w)*(j+w+1))
    high=F(r,(j+1-w)*(j+2))
    assert 0<=high<1
    return (F(s+1,j+1)*(1+low)-1,F(s+1,j+1)/(1-high)-1)

def parts(n,cap=None):
    if n==0:
        yield ()
        return
    for i in range(1,min(n,n if cap is None else cap)+1):
        for p in parts(n-i,i):
            yield (i,)+p

def dim(p):
    z=[a+len(p)-1-i for i,a in enumerate(p)]
    return (factorial(sum(p))*prod(a-b for i,a in enumerate(z) for b in z[i+1:])
            //prod(factorial(i) for i in z))

checks=0
for j in range(4,17):
    for r in range(1,14):
        s=j+r
        for mu in parts(r):
            if mu[0]>j:
                continue
            W=prod(F(j+i-m,j+i) for i,m in enumerate(mu,1))
            f=dim((j,)+mu)
            assert f==comb(s,r)*dim(mu)*W
            X=F(dim((j+1,)+mu),f)-1
            X2=F(s+1,j+1)*prod(1+F(m,(j+i-m)*(j+i+1))
                                  for i,m in enumerate(mu,1))-1
            assert X2==X
            w=max(mu[0],len(mu))
            if 2*w<=j:
                lo,hi=xbounds(j,r,w)
                assert lo<=X<=hi
                checks+=1
print("Exact hook and good-event bound checks:",checks)

# u=1/sqrt(j), alpha=r/j, w=b*sqrt(j). The symbolic expansion below
# is uniform on 0<=alpha<=C for each fixed C,b: after cancellation all
# denominators at u=0 are nonzero there. No limit in s at fixed j.
u,a,b=sp.symbols("u alpha b",positive=True)
j=1/u**2
r=a*j
s=j+r
w=b/u
g=s/(j+1)-1
ell=s*j/(s-1)-1
lo=(s+1)/(j+1)*(1+r/((j+w)*(j+w+1)))-1
hi=(s+1)/(j+1)/(1-r/((j+1-w)*(j+2)))-1
def series_coeffs(expr,n):
    num,den=sp.fraction(sp.cancel(expr))
    pn,pd=sp.Poly(num,u),sp.Poly(den,u)
    assert pd.nth(0)!=0
    out=[]
    for i in range(n+1):
        out.append(sp.factor((pn.nth(i)-sum(pd.nth(h)*out[i-h]
                                             for h in range(1,i+1)))/pd.nth(0)))
    return out

for name,x in (("lower X",lo),("upper X",hi)):
    xc=series_coeffs(x,3)
    assert xc[:3]==[a,0,a**2]
    # Multiplication by ell=O(u^-2) needs x only through order u^3.
    xt=sum(t*u**i for i,t in enumerate(xc))
    sc=series_coeffs(s+1+g-ell+(2*g-ell)*xt-xt**2,1)
    assert sp.expand(sc[0]-1-2*a)==0
    print(name,"coefficients of X through u^3:",xc,
          "; of normalized endpoint score through u^1:",sc)

# Exact rigorous numerical enclosures, not asymptotic evaluations.
# If r<=C*j and w=b*sqrt(j), b^2>=36C, RSK and a union bound give
# P_Plancherel(bad)<=2*binom(r,t)/t! <= 2*(9*r/t^2)^t <= 2*4^-floor(w),
# t=floor(w)+1. On good shapes w<=j/2 gives W_j>=4^(-r/j),
# since 1-z>=4^-z on [0,1/2]. Hence P_tilted(bad)<=4*16^C*4^-floor(w).
# All endpoint integrands have absolute value <=4(s+1)^2.
def enclose(j,r,C):
    s=j+r
    b=6*(isqrt(C-1)+1)
    w=b*isqrt(j)
    assert isqrt(j)**2==j and 2*w<=j and r<=C*j
    lo,hi=xbounds(j,r,w)
    g,L=F(s,j+1)-1,F(s*j,s-1)-1
    assert 2*g-L<0 and 0<=lo<=hi<=s
    def score(x):
        return s+1+g-L+(2*g-L)*x-x*x
    err=F(8*(s+1)**2*4*16**C,4**w)
    return score(hi)-err,score(lo)+err

for alpha in (F(1,2),F(1),F(2),F(5),F(10)):
    C=(alpha.numerator+alpha.denominator-1)//alpha.denominator
    for j in (10**4,10**6,10**8):
        r=int(alpha*j)
        lo,hi=enclose(j,r,C)
        print("r/j =",alpha,"j =",j,"1000*worst score enclosed by integers",
              (1000*lo//1,-((-1000*hi)//1)),"limiting score",1+2*alpha)
```
