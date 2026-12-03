```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb

# Independent coefficientwise verification of the unrestricted local identities.
# Work with r=y/(1-y); multiply every transition by (1+r)^2.
# The transform of a unit vector is read directly from the four geometric
# series in (r-AU)/[(1-AV)(1-BW)(1-CU)(1-rAW)].
@lru_cache(None)
def kernel(x, r):
    a,b,c = x
    return ([( (c, a-i, b+i), r**(i+1)) for i in range(a+1)]
            + [( (c+1, a-1-i, b+i), -r**i) for i in range(a)])

def transform(vec, r):
    out = defaultdict(int)
    for x,t in vec.items():
        for z,w in kernel(x,r):
            out[z] += t*w
    return {z:t for z,t in out.items() if t}

def advance(vec, side, u, v, r):
    active = defaultdict(int)
    closed = 0
    for (j,k,g),t in vec.items():
        for e in (0,1):
            p,q,dg = (e,v,e-u) if side=="L" else (u,e,v-e)
            if g+dg < 0:
                continue
            if (j,k,p,q)==(0,0,1,0):
                closed += t*(1+r)**2
            w = ((1+r) if p and j==0 else r)*((1+r) if not q and k==0 else 1)
            for middle in (0,1):
                jj,kk = j+middle-p,k+q-middle
                if min(jj,kk)>=0:
                    active[jj,kk,g+dg] += t*w
    return {z:t for z,t in active.items() if t},closed

# This cutoff is sufficient, not an extrapolation. In the local generating
# function a unit shift multiplies by a Laurent monomial and may subtract
# a coordinate-zero specialization. Each specialization of the kernel has
# a denominator dividing its original four-factor denominator. The same
# holds at U=V=W=1 for the mass equation, including the all-ones functional
# J=1/[(1-A)(1-B)(1-C)]. After clearing the common denominator, total
# A,B,C degree is at most 1 (numerator) + 4 (missing factors) + 1 (net
# pullback shift u-v) = 6. No negative powers remain because each residual
# is a formal power series. The cleared r-degree is at most 1+1+2=4.
# Thus height <=6 and five distinct r values certify both identities.
checked = 0
for ratio in (1,2,3,4,5):
    assert transform({(0,0,0):1},ratio)=={(0,0,0):ratio}
    for h in range(7):
        for a in range(h+1):
            for b in range(h-a+1):
                L = {(a,b,h-a-b):1}
                R = transform(L,ratio)
                for u,v in product((0,1), repeat=2):
                    LL,lc = advance(L,"L",u,v,ratio)
                    RR,rc = advance(R,"R",u,v,ratio)
                    assert transform(LL,ratio)==RR, (ratio,h,a,b,u,v,"active")
                    assert sum(LL.values())+lc+sum(RR.values())+rc == (
                        (1+ratio)**2*(1+sum(R.values()))
                    ), (ratio,h,a,b,u,v,"mass")
                    checked += 1
assert checked == 5*4*comb(9,3)
print("Local basis cases:",checked,"active residuals zero; mass residuals zero.")
print("Initial kernel T[e000]=r e000 verified at all five ratios.")
print("Exact cleared degree bounds: input height <=6, ratio degree <=4.")

# Independently verify the suffix rule, including prefixes that dip below
# -1 and later recover. ZQ uses the internal path as the lower Q boundary;
# QZ uses it as the upper Q boundary. Test the global Sylvester equation
# directly, without the intertwining kernel or the previous zeta recursions.
def included(p,q,n):
    return all((p>>k).bit_count()<=(q>>k).bit_count() for k in range(n))

def density(p,q,n,r):
    # Return (1+r)^(2n) Q_{p,q}(y), an integer.
    scale=(1+r)**2
    active={(0,0):1}
    closed=0
    for k in reversed(range(n)):
        u,v=(p>>k)&1,(q>>k)&1
        closed=(closed*scale if u==v else 0) + (
            active.get((0,0),0)*scale if (u,v)==(1,0) else 0)
        nxt=defaultdict(int)
        for (j,l),t in active.items():
            w=((1+r) if u and j==0 else r)*((1+r) if not v and l==0 else 1)
            for m in (0,1):
                jj,ll=j+m-u,l+v-m
                if min(jj,ll)>=0:
                    nxt[jj,ll]+=t*w
        active=nxt
    return closed+sum(active.values())

import numpy as np
for n,r in ((0,3),(5,2),(7,4)):
    d=1<<n
    Z=np.array([[int(included(p,q,n)) for q in range(d)] for p in range(d)],dtype=object)
    Q=np.array([[density(p,q,n,r) for q in range(d)] for p in range(d)],dtype=object)
    drops=[p^(1<<(p.bit_length()-1)) if p else 0 for p in range(d)]
    assert np.array_equal(Z@Q + r*(Q@Z), (1+r)**(2*n+1)*Z[drops,:])
    print("Direct positive-transfer Sylvester check: width",n+1,"ratio",r,
          "entries",d*d,flush=True)
```
