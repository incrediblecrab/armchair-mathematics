```python
from itertools import product
from math import isqrt
from fractions import Fraction as F

# Deleting v of degree D cannot increase R if every u~v satisfies
# sum_{x~u, x!=v} (sqrt(D/d_x)-2) <= 0 (use AM-GM on the two
# endpoint weight multipliers of each surviving edge).
# A clique of t vertices with d_x>=t contributes at most D/8:
# D/8 - (sqrt(D*t)-2*t) = 2*(sqrt(t)-sqrt(D)/4)**2.
# First delete extra pages in increasing degree. In a central neighbor's
# sum, the T-1 other central vertices each contribute <= -1, other pages
# contribute <= 0, and only two root cliques can contribute positively.
# Their combined D/4 is <= T-1 since D <= T-1.

# With no pages left, delete from a largest nonsingleton clique (size S).
# For an external neighbor u, the S-1 remaining twins each contribute -1.
# Check the affine bounds on the possible positive contributions for ALL S.
def affine_check(start, cost):
    slack = lambda s: s-1-cost(s)
    assert slack(start) >= 0 and slack(start+1) >= slack(start)
    return slack(start), slack(start+1)-slack(start)

for label, start, cost in [
    ("central: <=1 bad bag", 3, lambda s: F(5*s-1,8)),
    ("root: <=1 bad bag", 2, lambda s: F(4*s-1,8)),
    ("root: two bad bags, adjacent central sizes sum < S",
     2, lambda s: F(3*s-2,4)),
    ("nonroot arm: <=2 bad bags", 3, lambda s: F(3*s-1,4)),
]:
    print(label, "initial slack and slope:", affine_check(start, cost))

# Exceptional S=2: certify t*(sqrt(D/t)-2) <= budget by squaring.
for label,D,budget in [("central",9,F(1)), ("nonroot arm",5,F(1,2))]:
    assert all(D*t <= (2*t+budget)**2 for t in (1,2))
    print("S=2:",label,"per-bag upper bound",budget)

# After these reductions all bags are singletons and no extra pages remain.
# Store 12*(R-rad) exactly in the basis [1,sqrt(2),sqrt(3),sqrt(6)].
def arm(l):
    if l == 0: return (0,6,0,0)
    if l == 1: return (0,0,8,0)
    return (6*(l-2),6,4,2)

def gap(L):
    a,b,c = L
    r = (a+b+3)//2 + (a==c)
    return tuple(map(sum,zip((9-12*r,0,0,0),*(arm(l) for l in L))))

# For each of A-B, B-C, C, replace any value >=4 by 2 or 3
# of the same parity. This preserves ties, and every changed arm
# stays >=2. The gap is unchanged for the first two replacements;
# reducing C by 2k (shifting all three lengths) lowers the gap by k.
def reduce_lengths(L):
    a,b,c = L
    x,y,z = (v if v<4 else 2+v%2 for v in (a-b,b-c,c))
    return (x+y+z,y+z,z)

for x,y,z in product(range(13),repeat=3):
    L = (x+y+z,y+z,z)
    rep = reduce_lengths(L)
    delta = tuple(u-v for u,v in zip(gap(L),gap(rep)))
    assert delta == (6*(L[2]-rep[2]),0,0,0)

cases = [(x+y+z,y+z,z) for x,y,z in product(range(4),repeat=3)]
Q = 10**12
def bounds(h):
    lo = hi = h[0]*Q
    for b,n in zip(h[1:],(2,3,6)):
        k = isqrt(n*Q*Q)
        lo += min(b*k,b*(k+1))
        hi += max(b*k,b*(k+1))
    return lo,hi

for label,pred in [
    ("overall",lambda a,b,c: True),
    ("positive tied",lambda a,b,c: a==c and c>0),
    ("two longest tied",lambda a,b,c: a==b>c),
    ("unique longest",lambda a,b,c: a>b),
]:
    pool = [(gap(L),L) for L in cases if pred(*L)]
    h,L = min(pool,key=lambda p:(bounds(p[0])[0],p[1]))
    assert bounds(h)[0]>0
    assert all(g==h or bounds(h)[1]<bounds(g)[0] for g,_ in pool)
    print(label,"minimum gap coefficients /12:",h,"attained at",L)
print("unbounded length classes:",len(cases))
```
