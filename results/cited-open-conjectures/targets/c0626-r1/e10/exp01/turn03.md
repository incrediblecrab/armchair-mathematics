```python
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
import numpy as np

# Every inverse-Kemnitz support has four distinct reductions mod 3:
# if a=b mod 3, then 3a+6b=0 mod 9. Three distinct collinear
# reductions give 3a+3b+3c=0 mod 9. Thus EVERY ordered triple
# is an affine frame over Z/9, so normalization misses no support.
O,E,U=(0,0),(1,0),(0,1)
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
def sub(a,b):
    return tuple((x-y)%9 for x,y in zip(a,b))
def frame(a,b,c,d):
    e,f,v=sub(b,a),sub(c,a),sub(d,a)
    inv=pow(det(e,f)%9,-1,9)
    return (inv*det(v,f)%9,inv*det(e,v)%9)
counts9=[(a,b,c,9-a-b-c) for a,b,c in product(range(9),repeat=3)
         if 0<=9-a-b-c<=8]
supports=[]
for d in product(range(9),repeat=2):
    if d in (O,E,U): continue
    P=(O,E,U,d)
    if any((b+c*0+t*d[0])%9==0 and (c+t*d[1])%9==0
           for a,b,c,t in counts9): continue
    assert all(det(sub(b,a),sub(c,a))%3 for a,b,c in combinations(P,3))
    supports.append(d)

profiles=((26,26,17,8),(26,17,17,17))
def canonical(d,h):
    P=(O,E,U,d)
    return min((frame(*(P[i] for i in perm)),tuple(h[i] for i in perm))
               for perm in permutations(range(4)))
orbits=Counter(canonical(d,h) for d in supports for profile in profiles
               for h in set(permutations(profile)))
print("normalized fourth sites",sorted(supports))
print("unweighted affine orbits",len({canonical(d,(8,)*4) for d in supports}),
      "weighted affine orbits",len(orbits),"normalized weighted instances",sum(orbits.values()))

# Check ALL top-digit lifts simultaneously. In F3[C27^3] the
# augmentation ideal J satisfies J^79=0. Changing any tagged pair
# by 3v changes its factor by an element of J^3, times 76 remaining
# factors in J. Thus F depends only on pair residues mod 3. Multiplying
# F by [3v] leaves it unchanged, so its coefficients are fiberwise
# constant. The last two coordinates are the actual spatial sum, not a
# no-carry approximation. The first is the pair count mod 27.
def coefficient_cube(P,h):
    F=np.zeros((27,27,27),dtype=np.int8)
    F[0,0,0]=1
    for (x,y),n in zip(P,h):
        for j in range(n):
            F=(F-np.roll(F,(1,x,y),(0,1,2)))%3
    assert all(np.array_equal(F,np.roll(F,3,axis=i)) for i in range(3))
    return F
Q=[C for C in combinations(range(1,8),4) if C[0]^C[1]^C[2]^C[3]==0]
A=np.array([[i in C for i in range(1,8)] for C in Q],dtype=int)
I=2*A.T-1
assert np.array_equal(I@A,4*np.eye(7,dtype=int))

stats=Counter()
patterns=Counter()
left=[]
for (d,h),size in sorted(orbits.items()):
    P=(O,E,U,d)
    F=coefficient_cube(P,h)
    f0=int(F[0,0,0])
    # With no intact 27- or 54-pair zero, only the empty indexed
    # subset contributes at the identity, so its coefficient is 1.
    if f0!=1:
        patterns[(h,f0,None)]+=1
        stats["pair-only exclusion"]+=1
        continue
    # For a singleton quadruple of spatial sum q one needs 25 or
    # 52 pairs of sum -q. These are precisely the lengths -2 mod 27.
    H=tuple(3*x+y for x,y in product(range(3),repeat=2) if F[-2,-x,-y]==0)
    patterns[(h,f0,H)]+=1
    if len(H)>3:
        left.append((d,h,H,"large hole set"))
        continue
    P3={3*(x%3)+y%3 for x,y in P}
    assert len(P3)==4
    alive=0
    if H:
        q=np.array(list(product(H,repeat=7)),dtype=np.int16)
        sing=3*((q//3)@I.T%3)+((q%3)@I.T%3)
        odd=3*(2*(sing//3)%3)+(2*(sing%3)%3)
        covered=sum(np.any(odd==s,axis=1).astype(int) for s in P3)
        # One- or two-pair changes cannot replace a site (each has
        # >=8 copies) or change its count (all counts are 8 mod 9).
        # Singleton swaps thus force odd labels monochromatic mod 9.
        # All pairings of four even-label endpoints must preserve the
        # two sums, forcing three endpoints equal. At most one site
        # with >=8 copies can be supplied solely by that even label.
        alive=int(np.count_nonzero(covered>=3))
    stats["quad assignments"]+=len(H)**7
    stats["surviving assignments"]+=alive
    if alive: left.append((d,h,H,alive))
    else: stats["quad/re-pair exclusion"]+=1
print("coefficient and hole patterns (weighted orbit counts):")
for key,n in patterns.items(): print(key,n)
print("totals",dict(stats),"unresolved weighted representatives",left)
```
