```python
from functools import lru_cache
from itertools import product
from sympy import ZZ
from sympy.polys.rings import ring

# The recovered kernel has numerator r-AU, not r-AU-r^2 AWC U.
# Prove the four identities as rational-function identities, without
# truncating any gap, width, or polynomial degree.
R,r,A,B,C,U,V,W = ring("r,A,B,C,U,V,W", ZZ)
one,zero = R.one,R.zero
X = (A,B,C,U,V,W)
scale = (1+r)**2

@lru_cache(None)
def cleared(kind,mask,mass):
    # Return the specialization times the ORIGINAL common denominator.
    z = tuple(zero if mask>>i & 1 else one if mass and i>=3 else x
              for i,x in enumerate(X))
    a,b,c,u,v,w = z
    den = (1-A*(one if mass else V), 1-B*(one if mass else W),
           1-C*(one if mass else U), 1-r*A*(one if mass else W))
    if kind=="T":
        num = r-a*u
        active = (bool(a*v),bool(b*w),bool(c*u),bool(a*w))
    else:
        assert mass
        num = one
        active = (kind=="J" and bool(a),kind=="J" and bool(b),bool(c),False)
    for f,keep in zip(den,active):
        if not keep:
            num *= f
    return num

@lru_cache(None)
def mon(powers,mass):
    ans = one
    for i,(x,k) in enumerate(zip(X,powers)):
        if not mass or i<3:
            ans *= x**(1+k)
    return ans

def raw(kind,mask,mass):
    return mon((0,)*6,mass)*cleared(kind,mask,mass)

def axis(delta,base,exception,pull):
    power = -delta if pull else delta
    terms = [(False,base)]
    if power<0:
        terms.append((True,-base))
    if exception:
        assert delta<=0
        if not delta:
            terms.append((True,exception))
    return power,terms

def step(kind,u,v,left,mass):
    start = 0 if left else 3
    total = zero
    for e,mid in product((0,1),repeat=2):
        p,q,dg = (e,v,e-u) if left else (u,e,v-e)
        op = [axis(mid-p,r,one if p else zero,left),
              axis(q-mid,one,zero if q else r,left),
              axis(dg,one,zero,left)]
        powers = [0]*6
        powers[start:start+3] = [o[0] for o in op]
        subtotal = zero
        for terms in product(*(o[1] for o in op)):
            mask,wt = 0,one
            for i,(freeze,k) in enumerate(terms,start):
                if freeze:
                    mask |= 1<<i
                wt *= k
            subtotal += wt*cleared(kind,mask,mass)
        total += mon(tuple(powers),mass)*subtotal
    return total

assert cleared("T",0,False)==r-A*U
for u,v in product((0,1),repeat=2):
    local = step("T",u,v,True,False) - step("T",u,v,False,False)
    mass = step("J",u,v,True,True) + step("T",u,v,False,True)
    if not v:
        mass += scale*raw("CL",0,True)
    if u:
        mass += scale*raw("T",(1<<3)|(1<<4),True)
    mass -= scale*(raw("J",0,True)+raw("T",0,True))
    print("input bits",u,v,"active intertwining residual",local,
          "active plus closed mass residual",mass,flush=True)
    assert not local and not mass

# At input gap zero on all three axes, T sends the initial left
# active weight s to the right weight y=r*s. Past a boundary-prefix
# deficit of one there is no active weight; closed paths carry on
# uniquely until a deficit of two, when the DZ entry is zero.
assert (r-A*U).evaluate(A,0).evaluate(B,0).evaluate(C,0)==r
print("Verified exact identities at unrestricted gap height, including initial weight.")
```
