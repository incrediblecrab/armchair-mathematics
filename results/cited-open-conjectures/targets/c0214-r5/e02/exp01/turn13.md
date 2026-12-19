```python
from functools import lru_cache
from itertools import product
from sympy import ZZ
from sympy.polys.rings import ring

# Test the local invariants at ALL gap heights using their rational
# generating function. r=y/(1-y); A,B,C mark input gaps a,b,c of ZQ;
# U,V,W mark output gaps j,k,l of QZ. Coefficients describe R=T L.
R,r,A,B,C,U,V,W = ring("r,A,B,C,U,V,W", ZZ)
one,zero = R.one,R.zero
X = (A,B,C,U,V,W)
scale = (1+r)**2

# Proposed intertwiner, extracted from the reachable-state relations:
# T = r/[(1-AV)(1-BW)(1-CU)]
#   + r^2 AW/[(1-AV)(1-BW)(1-rAW)]
#   - AU/[(1-AV)(1-BW)(1-CU)(1-rAW)].
# All three summands preserve a+b+c=j+k+l.
@lru_cache(None)
def cleared(kind,mask,mass):
    z = tuple(zero if mask>>i & 1 else one if mass and i>=3 else x
              for i,x in enumerate(X))
    a,b,c,u,v,w = z
    den = (1-A*(one if mass else V), 1-B*(one if mass else W),
           1-C*(one if mass else U), 1-r*A*(one if mass else W))
    if kind=="T":
        active = (bool(a*v),bool(b*w),bool(c*u),bool(a*w))
        terms = [(r,(0,1,2)),(r*r*a*w,(0,1,3)),(-a*u,(0,1,2,3))]
    else:
        assert mass
        active = (bool(a),bool(b),bool(c),False)
        # J sums over every input triple. CL sums over a=b=0.
        terms = [(one,(0,1,2) if kind=="J" else (2,))]
    ans=zero
    for num,used in terms:
        for i,f in enumerate(den):
            if i not in used or not active[i]:
                num = num*f
        ans += num
    return ans

@lru_cache(None)
def shiftmon(powers,mass):
    ans=one
    for i,(x,k) in enumerate(zip(X,powers)):
        if not mass or i<3:
            ans *= x**(1+k)
    return ans

def raw(kind,mask,mass):
    return shiftmon((0,)*6,mass)*cleared(kind,mask,mass)

def axis(delta,base,exception,pull):
    # For a push, a decrement discards the old constant coefficient.
    # For a pull, an increment discards the new constant coefficient.
    power = -delta if pull else delta
    terms=[(False,base)]
    if power<0:
        terms.append((True,-base))
    if exception:
        assert delta<=0
        if not delta:
            terms.append((True,exception))
    return power,terms

def step(kind,u,v,left,mass):
    # left: pull back from the ZQ state after the step.
    # right: push forward from the QZ state before the step.
    # Every active transition is multiplied by (1+r)^2.
    start=0 if left else 3
    total=zero
    for e,mid in product((0,1),repeat=2):
        p,q,dg=(e,v,e-u) if left else (u,e,v-e)
        op=[axis(mid-p,r,one if p else zero,left),
            axis(q-mid,one,zero if q else r,left),
            axis(dg,one,zero,left)]
        powers=[0]*6
        powers[start:start+3]=[v[0] for v in op]
        common=shiftmon(tuple(powers),mass)
        subtotal=zero
        for terms in product(*(v[1] for v in op)):
            mask=0
            wt=one
            for i,(freeze,k) in enumerate(terms,start):
                if freeze:
                    mask |= 1<<i
                wt *= k
            subtotal += wt*cleared(kind,mask,mass)
        total += common*subtotal
    return total

success=True
for u,v in product((0,1),repeat=2):
    # T L_uv = R_uv T on the active states.
    local = step("T",u,v,True,False)-step("T",u,v,False,False)
    # Combined mass, including transitions into the already-closed Q
    # state, must be unchanged. An individual side need not conserve it.
    mass = step("J",u,v,True,True)+step("T",u,v,False,True)
    if v==0:
        mass += scale*raw("CL",0,True)
    if u==1:
        mass += scale*raw("T",(1<<3)|(1<<4),True)
    mass -= scale*(raw("J",0,True)+raw("T",0,True))
    print("boundary bits",u,v,"active intertwiner residual monomials",len(local),
          "combined mass residual monomials",len(mass),flush=True)
    for name,p in (("local",local),("mass",mass)):
        if p:
            print(name,"first residual terms",list(p.terms())[:3],flush=True)
            success=False
print("unbounded-height formal identities:",success)
```
