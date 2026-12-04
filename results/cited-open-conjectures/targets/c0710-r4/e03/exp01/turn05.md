```python
from itertools import combinations
from functools import reduce
from operator import xor
from math import prod
from sympy import primerange

cases = [(11,14,17,32,47,52), (0,11,14,17,32,47), (0,1,4,14,17,32)]

def cls(p,n):
    assert n
    if p == 0:
        return int(n < 0)
    v = 0
    while n%p == 0:
        n //= p
        v ^= 1
    if p == 2:
        return v | ((n%8 in (3,7))<<1) | ((n%8 in (3,5))<<2)
    return v | ((pow(n%p,(p-1)//2,p)!=1)<<1)

def pack(t):
    return sum(a<<(3*i) for i,a in enumerate(t))

def branch(e,i):
    return tuple(e[i]-s if j!=i else prod(e[i]-r for r in e if r!=s)
                 for j,s in enumerate(e))

def image(p,e):
    # Image on the curve, not the subgroup spanned by the image.
    I = {0} | {pack([cls(p,a) for a in branch(e,i)]) for i in range(5)}
    def add(t):
        if reduce(xor,t,0)==0:
            I.add(pack(t))
    if not p:
        for tick in sorted(e):
            add([int(2*tick+1 < 2*s) for s in e])
        return I
    precision = 3 if p==2 else 1
    def vp(n):
        k = 0
        while n%p == 0:
            k += 1
            n //= p
        return k
    bound = max(vp(s-r) for s,r in combinations(e,2))+precision
    # If k=max_i v_p(z-e_i) >= bound, all but one squareclass match
    # the closest branch; the product condition forces the last one.
    units = [u for u in range(1,p**precision) if u%p]
    for k in range(bound):
        for r in e:
            for u in units:
                z = r+p**k*u
                if z not in e:
                    add([cls(p,z-s) for s in e])
    # At denominators of larger valuation all classes agree and are
    # forced trivial. For the remaining denominators use p^(2k) scaling.
    for k in range(1,precision):
        for u in units:
            add([cls(p,p**k*(u-s*p**k)) for s in e])
    return I

for S in cases:
    D = prod(s-S[0] for s in S[1:])
    e = tuple(-D//(s-S[0]) for s in S[1:])
    gens = [branch(e,i) for i in range(4)]+[tuple(-s for s in e)]
    bad = [p for p in primerange(2,53) if p==2 or len({s%p for s in S})!=6]
    survive = set(range(32))
    print("S",S,"bad",bad)
    for p in [0]+bad+[p for p in primerange(3,154) if p not in bad]:
        g = [pack([cls(p,a) for a in v]) for v in gens]
        locids = [reduce(xor,(g[j] for j in range(5) if t>>j&1),0) for t in range(32)]
        I = image(p,e)
        allowed = {t for t in range(32) if locids[t] in I}
        lost = sorted(survive-allowed)
        if lost or (S==cases[0] and p in [0]+bad):
            print(" p",p,"newly excluded",lost,"mask25 allowed",25 in allowed)
        survive &= allowed
        if survive=={0,1,2,4,8,15,16}:
            break
    print("surviving global masks",sorted(survive),
          "known-point masks",[0,1,2,4,8,15,16])
```

