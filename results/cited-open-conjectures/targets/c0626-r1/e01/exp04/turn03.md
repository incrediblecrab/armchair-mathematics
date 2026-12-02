```python
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction

# Try to cover all q divisible by 4, not just finitely many powers of 2.
types = tuple(product(range(3), repeat=4))
use = {t: (t[0]+t[2], t[1]+t[3]) for t in types}

@lru_cache(None)
def steps(t, rev):
    a,b,c,d = t
    U,V = use[t]
    z = [set() for _ in range(4)]
    for i,j,k,l in product(range(a+1),range(b+1),range(c+1),range(d+1)):
        end = (k+l)%2
        start = (i+j+end)%2
        x,y = i+k,j+l
        z[2*start+end].add((U-x,V-y) if rev else (x,y))
    return z

@lru_cache(None)
def arc(W,t,n,rev):
    if n == 0:
        return (1,0,0,1)
    old = arc(W,t,n-1,rev)
    out = [0]*4
    for s in (0,1):
        for k in (0,1):
            v = old[2*s+k]
            if v:
                for e in (0,1):
                    for x,y in steps(t,rev)[2*k+e]:
                        out[2*s+e] |= v << (x+W*y)
    return tuple(out)

def dilate(z,f,s):
    step = 1
    while f:
        k = min(step,f)
        z |= z << (k*s)
        f -= k
        step *= 2
    return z

@lru_cache(12000)
def filled(W,t,h,f,g):
    return tuple(dilate(dilate(z,f,1),g,W) for z in arc(W,t,h,False))

def hit(a,b,d):
    return bool(a & (b<<d)) if d>=0 else bool((a<<-d) & b)

def capacities(q,h,u,v):
    m = 2*q-h
    U,V = use[u],use[v]
    return (3*q-h*U[0]-m*V[0],3*q-h*U[1]-m*V[1])

@lru_cache(100000)
def profile(q,h,u,v,increment):
    # Three bits per j. An anchor with a crossing path visits both states
    # in BOTH arcs. It can accept same-state loops at arbitrary states.
    W,m = 3*q+1,2*q-h
    f,g = capacities(q,h,u,v)
    f -= not increment
    assert min(f,g) >= 0
    A,B = filled(W,u,h,f,g),arc(W,v,m,True)
    vx,vy = use[v]
    result = 0
    for j in (1,2,3):
        d = (3-j)*q+W*j*q-m*(vx+W*vy)
        z = hit(A[0],B[0],d)
        o = hit(A[3],B[3],d)
        if increment:
            flex = z or o or hit(A[0],B[3],d) or hit(A[3],B[0],d)
        else:
            flex = hit(A[1],B[2],d) or hit(A[2],B[1],d)
        result |= (int(z)+2*int(flex)+4*int(o)) << (3*(j-1))
    return result

# Consecutive Farey rays have determinant 1, so every integer point in
# their open cone has UNIQUE positive integer coefficients. All roots
# of the two capacity forms in [0,1] occur among these rays.
slopes = sorted({Fraction(s,r) for r in range(1,5) for s in range(r+1)})
rays = [(x.denominator,x.numerator) for x in slopes]
cones = [(r,) for r in rays]+list(zip(rays,rays[1:]))
assert all(r*t-s*p==1 for (r,s),(p,t) in zip(rays,rays[1:]))

total = Counter()
examples = []
badtypes = Counter()
for cone in cones:
    seeds = []
    for coeff in product(range(1,5),repeat=len(cone)):
        q = sum(i*r for i,(r,s) in zip(coeff,cone))
        h = sum(i*s for i,(r,s) in zip(coeff,cone))
        if q%4 == 0:
            seeds.append((q,h))
    stat = Counter()
    for u,v in product(types,repeat=2):
        if any(min(capacities(r,s,u,v))<0 for r,s in cone):
            continue
        masks = [profile(4*r,4*s,u,v,True) for r,s in cone]
        for q,h in seeds:
            f,g = capacities(q,h,u,v)
            if f<1 or g<0:
                continue
            anchor = profile(q,h,u,v,False)
            common = anchor
            for mask in masks:
                common &= mask
            stat["covered" if common else "unresolved"] += 1
            if not common:
                badtypes[u,v] += 1
                if len(examples)<20:
                    examples.append((cone,q,h,u,v,oct(anchor),[oct(x) for x in masks]))
    total.update(stat)
    print("rays (q,h)",cone,dict(stat),flush=True)

print("TOTAL",dict(total),"unresolved type pairs",len(badtypes),
      "most frequent",badtypes.most_common(6),"examples",examples)
```
