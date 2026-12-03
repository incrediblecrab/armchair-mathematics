```python
from math import comb, isqrt
from fractions import Fraction as F
from bisect import bisect_right
from collections import Counter
import numpy as np

# Aim to close the fixed-p asymptotic branch, including p=86,94,100.
# Let x=lambda*sqrt(p), and H=E|Z+lambda*S_p|. Replace the p signs
# one at a time by normals. For g(v)=E|Z+v|, ||g''''||_infty<=sqrt(2/pi).
# Taylor through order 3 therefore costs <=sqrt(2/pi)*lambda^4*(1+3)/24
# per replacement. For 0<=x<=2, x^4/(6*sqrt(1+x^2))<6/5. Consequently
# H^2 < alpha(p)*(1+x^2). For x>=2, H(x)/x is nonincreasing by Jensen
# (the added normal has decreasing variance), so the small-block axis
# suffices if 4*k >= 5*alpha(p)*p.
def alpha(p):
    return (F(798,1000)*(1+F(6,5*p)))**2

# Improved two-prime test for a ternary sequence h of degree <=d.
# For r prime, h(k+r)-h(k) is congruent to Delta^r h(k) mod r,
# a Newton polynomial of degree <=d-r. If d<r it vanishes mod r.
# Otherwise, if 5(d-r)<min(r,p-r+1), composing with
# (Y+2)(Y+1)Y(Y-1)(Y-2) gives the zero polynomial over F_r.
# Thus the r-step difference is constant mod r, hence over Z (r>=5).
# The FIRST DIFFERENCE of h then has actual period r on its p values.
# Two periods r<s yield at least p-s+min(r,p-s) distinct roots of
# Delta_(s-r) Delta_1 h, which has degree <=d-2. Then h is affine;
# a nonconstant affine sequence of length >3 cannot be ternary.
M=1_000_000
sv=bytearray(b'\1')*(M+201)
sv[:2]=b'\0\0'
for r in range(2,isqrt(len(sv)-1)+1):
    if sv[r]:
        sv[r*r::r]=b'\0'*len(sv[r*r::r])
pr=[r for r in range(len(sv)) if sv[r]]

def rigid_primes(p,d):
    k=bisect_right(pr,max(3,5*d//6,(5*d-p-1)//4))
    r,s=pr[k:k+2]
    assert 5*(d-r)<min(r,p-r+1) or r>p
    return s<p and p-s+min(r,p-s)>=d-1

# Small residual cases: impose all valid constant-shift equations on
# h in the Newton basis, exact rank modulo 1009 (real rank >= mod rank).
def rank_test(p,d):
    assert p<1009
    V=np.array([[comb(k,j)%1009 for j in range(2,d+1)] for k in range(p+1)],
               dtype=np.int64)
    V=np.diff(V,axis=0)%1009
    piv={}
    for r in pr:
        if r>p:
            break
        if r<5:
            continue
        s=r
        while s<p:
            if 5*(d-s)<min(r,p-s+1):
                for z in (V[s:]-V[:-s])%1009:
                    for j in range(d-1):
                        if z[j]:
                            if j not in piv:
                                piv[j]=z*pow(int(z[j]),-1,1009)%1009
                                break
                            z=(z-z[j]*piv[j])%1009
            s*=r
    return len(piv)==d-1

# Alpha needs no floating approximation. Mixed degree >=alpha(p)*p
# in the small variable plus >=0.665*q in the large variable suffices.
stats=Counter()
bad=[]
for p in [86,94]+list(range(100,M+1)):
    num=(798*(5*p+6))**2
    den=(5000*p)**2
    d=(num*p-1)//den
    k=pr[bisect_right(pr,p+1)-1]-1
    assert 200*num<133*den and 4*k*den>=5*num*p
    if rigid_primes(p,d):
        stats["two primes"]+=1
    elif p<1009 and rank_test(p,d):
        stats["finite rank"]+=1
    else:
        bad.append((p,d))
print("fixed p through 10^6:",dict(stats),"unresolved",bad,flush=True)

# Elementary extension past 10^6, without assuming an explicit PNT error
# bound. Every X>=10^6 has two primes in (.55X,.68X]; this interval gives
# the above rigidity test for d<=.64X. Applying it at X=p/.68 also gives
# an axis prime >(.55/.68)p, enough here. Verify arithmetic ingredients.
def kernel(k):
    return k-k//2-k//3-k//5+k//30
assert all(kernel(k) in (0,1) and kernel(k+30)==kernel(k) for k in range(30))
assert all(kernel(k)==1 for k in range(1,6))
assert 2**15*3**10*5**6*4**27 > 30*11**27  # c>.9 using e<11/4
assert sum(F(14**j,__import__('math').factorial(j)) for j in range(35))>M
assert alpha(M)<F(16,25)
assert 4*(F(55,68)-F(1,M))>=5*alpha(M)

# With psi the Chebyshev sum over prime powers and
# T(x)=sum Lambda(m)*kernel(floor(x/m)), one has
# T(x)<=psi(x)<=T(x)+psi(x/6), and |T(x)-cx|<=5(1+log(1+x))
# by the integral bounds for log(floor(y)!), with
# c=(log(2^15*3^10*5^6/30))/30. Iteration gives, for a=.55X,b=.68X,
# psi(b)-psi(a) >= .02*c*X - 5*(2+log X)^2.
# All proper prime powers <=b contribute at most sqrt(X)*log X.
# A single prime contributes <=log X. The normalized errors below are
# decreasing for X>=10^6, so certification at 10^6 suffices.
assert F(18,1000)*M > 5*(2+14)**2 + 1000*14 +14
print("prime interval for X>=10^6: coefficient margin",
      F(18,1000)-F(5*16**2+1000*14+14,M),flush=True)

# The same large-X prime interval removes the upper arity cutoff on 1+q:
# Turn 9's variance/prime reduction gives d<.64q+1. Use the actual
# smaller coefficient for q>=10^6 (monotone odd arities), absorbing +1.
b=1001
assert F((b*comb(b-1,(b-1)//2))**2,b*4**(b-1))+F(1,M)<F(16,25)
print("1+q: large-q degree and symmetric-axis cutoffs verified",flush=True)
```
