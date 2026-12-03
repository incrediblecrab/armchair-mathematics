```python
from functools import lru_cache
from itertools import product
from sympy import ZZ
from sympy.polys.rings import ring

# Final unrestricted certificate. Input variables A,B,C encode the
# left active state; output variables U,V,W encode the right active state.
P,r,A,B,C,U,V,W = ring("r,A,B,C,U,V,W", ZZ)
X = (A,B,C,U,V,W)
one,zero = P.one,P.zero
scale = (1+r)**2

# T on f(U,V,W) can alternatively be written as
# [(rV-U)f(V,W,U)+(U-r^2 W)f(rW,W,U)]/(V-rW).
# Thus (f+Tf)(1,1,1)=(1+r) f(r,1,1) and (Tf)(0,0,1)=r f(r,1,0).
# This makes the mass certificate a left-state-only calculation.
@lru_cache(None)
def clear(kind, mask):
    a,b,c,u,v,w = [zero if mask >> i & 1 else x for i,x in enumerate(X)]
    if kind == "T":
        numerator = r-a*u
        original = (A*V,B*W,C*U,r*A*W)
        specialized = (a*v,b*w,c*u,r*a*w)
    else:
        original = (r*A,B,C)
        if kind == "phi":           # f(r,1,1)
            numerator,specialized = one,(r*a,b,c)
        elif kind == "leftclose":   # f(0,0,1)
            numerator,specialized = one,(zero,zero,c)
        else:                      # (Tf)(0,0,1)=r f(r,1,0)
            assert kind == "rightclose"
            numerator,specialized = r,(r*a,b,zero)
    for old,new in zip(original,specialized):
        if not new:
            numerator *= 1-old
    return numerator

def step(kind,u,v,left):
    total = zero
    axes = range(3) if left else range(3,6)
    for e,m in product((0,1), repeat=2):
        p,q,dg = (e,v,e-u) if left else (u,e,v-e)
        deltas = (m-p,q-m,dg)
        weights = ((r,one if p else zero),(one,zero if q else r),(one,zero))
        powers = [0]*6
        choices = []
        for i,delta,(base,extra) in zip(axes,deltas,weights):
            shift = -delta if left else delta
            powers[i] = shift
            # A downward shift discards the constant term. Exceptions
            # apply at old coordinate zero only when the step is legal.
            atzero = -base if shift<0 else zero
            if delta==0:
                atzero += extra
            choices.append([(0,base)]+([(1<<i,atzero)] if atzero else []))
        f = one
        for x,power in zip(X,powers):
            f *= x**(1+power)
        for (i,b),(j,c),(k,d) in product(*choices):
            total += f*b*c*d*clear(kind,i|j|k)
    return total

def raw(kind):
    return A*B*C*U*V*W*clear(kind,0)

for u,v in product((0,1),repeat=2):
    active = step("T",u,v,True)-step("T",u,v,False)
    mass = ((1+r)*(step("phi",u,v,True)-scale*raw("phi"))
            + scale*((1-v)*raw("leftclose")+u*raw("rightclose")))
    assert active==zero and mass==zero
    print("bits",u,v,"unrestricted active residual:",active,
          "unrestricted mass residual:",mass)

# Input-degree-zero coefficient, taken without changing polynomial rings.
initial = sum((c*r**ex[0] for ex,c in clear("T",0).terms()
               if not any(ex[1:])),zero)
assert initial==r
print("Initial right/left weight ratio:",initial)
print("All identities over Z[r,A,B,C,U,V,W]; no height or width cutoff.")
```
