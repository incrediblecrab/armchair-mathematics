```python
from fractions import Fraction as F
from math import isqrt, lcm

q = 2016
def weights(c):
    b = (-F(83328,q) + 60*(1-F(1,q)) + 1284*c)/336
    return (1-F(1,q)-b-c,b,c)

def cost(w,t):
    return sum(a*x*x for a,x in zip(w,t))

# The full HNF gives y=x+168b, z=x+6b+108d, k=z mod 2016.
# Enumerate the closed bounding ellipsoid: every strict violation is inside.
def bounded(w):
    den = lcm(*(a.denominator for a in w))
    A,B,C = (int(a*den) for a in w)
    cap = den*q//4
    bx = isqrt(cap//A)
    for x in range(-bx,bx+1):
        cy = cap-A*x*x
        by = isqrt(cy//B)
        for y in range(-by+(x+by)%168,by+1,168):
            cz = cy-B*y*y
            bz = isqrt(cz//C)
            z0 = x+6*((y-x)//168)
            for z in range(-bz+(z0+bz)%108,bz+1,108):
                yield (x,y,z)

def score(c,t):
    r = t[2]%q
    return q*cost(weights(c),t)-r*(q-r)

def scan(c):
    w = weights(c)
    assert min(w)>0
    triples = list(bounded(w))
    bad = [(score(c,t),t) for t in triples if t[2]%q and score(c,t)<0]
    eq = [t for t in triples if t[2]%q and score(c,t)==0]
    return bad,eq,len(triples)

old = F(1,8192)
print("c, violating residues, violating triples, tight residues, bounded triples")
for c in [old,F(1,384),F(1,128),F(1,112),F(1,108),F(1,100),F(1,96),F(1,64),F(1,32)]:
    bad,eq,nt = scan(c)
    print(c,len({t[2]%q for _,t in bad}),len(bad),
          sorted({t[2]%q for t in eq}),nt,flush=True)
    if c==old:
        print("largest old gap and theta",min(bad))

good = F(1,64)
assert not scan(good)[0]
bad = scan(old)[0]
# A constraint satisfied at both endpoints holds throughout the segment.
# Thus the exact first feasible parameter is determined by the old violations.
roots = []
for lhs,t in bad:
    slope = (score(good,t)-lhs)/(good-old)
    assert slope>0
    roots.append((old-lhs/slope,t))
start = max(rr for rr,t in roots)
active = [t for rr,t in roots if rr==start]
bad,eq,nt = scan(start)
assert not bad and all(score(start,t)==0 for t in active)
print("first feasible square weight",start,"weights",weights(start),
      "newly tight",active,"all tight residues",sorted({t[2]%q for t in eq}),flush=True)

# Check the unrestricted pair LP's class-probability rows on this rational
# point. Unlisted zero-content shapes are allowed and assigned zero, not
# discarded as constraints on other solutions.
from functools import cache
from itertools import combinations
from math import factorial,prod
n = 64
fac = [factorial(i) for i in range(100)]
shapes = [(13,11,8,6,6,5,4,3,3,2,1,1,1),
          (14,11,8,6,5,4,4,3,3,2,1,1,1,1),(8,)*8]
assert all(sum(a*(a-1)//2-i*a for i,a in enumerate(lam))==0 for lam in shapes)
def beta(lam):
    return tuple(x+len(lam)-1-i for i,x in enumerate(lam))
@cache
def dim(b):
    s = sum(b)-len(b)*(len(b)-1)//2
    v,r = divmod(fac[s]*prod(x-y for x,y in combinations(b,2)),prod(fac[x] for x in b))
    assert not r
    return v
@cache
def chi(b,c):
    if not c:
        return dim(b)
    ans = 0
    for i,x in enumerate(b):
        y=x-c[0]
        if y>=0 and y not in b:
            bb=tuple(sorted(b[:i]+b[i+1:]+(y,),reverse=True))
            ans+=(-1)**sum(y<t<x for t in b)*chi(bb,c[1:])
    return ans
betas = list(map(beta,shapes))
dims = list(map(dim,betas))
w = weights(start)
S = sum(a/d for a,d in zip(w,dims))
target = F(1,8192)
maxcen = ((F(1,q)-target)/S)**2
limit = maxcen.numerator//maxcen.denominator
def fullparts(rest,cap,prefix=()):
    if not rest:
        yield prefix
        return
    for d in range(min(rest,cap),0,-1):
        yield from fullparts(rest-d,d,prefix+(d,))
from collections import Counter
seen=odd=orth=0
special=[]
centfactor = {(d,m):d**m*fac[m] for d in range(1,n+1) for m in range(1,n//d+1)}
for p in fullparts(n,n):
    seen+=1
    if (n-len(p))%2:
        odd+=1
        continue
    cen = prod(centfactor[h] for h in Counter(p).items())
    if cen<=limit:
        orth+=1
        continue
    c=tuple(d for d in p if d!=1)
    f=F(1,q)+sum(a*F(chi(b,c),d) for a,b,d in zip(w,betas,dims))
    special.append((c,f))
print("partition counts: total, odd, even covered by orthogonality, exceptional",
      seen,odd,orth,len(special))
for c,f in special:
    print("exception",c,"f",f)
print("nonnegative",all(f>=0 for _,f in special),
      "below target",[(c,f) for c,f in special if f<target],
      "new/old first weight",w[0]/weights(old)[0],flush=True)
```
