```python
from collections import Counter
from functools import lru_cache
from math import isqrt
import networkx as nx
import sympy as s

# Test the reduced one-core hypothesis for REGULAR cores of every order
# and BIREGULAR BIPARTITE cores of every order, not just complete ones.
Z = s.Integer
sqrt = s.sqrt
def sg(x):
    z = s.sign(s.simplify(x))
    assert z in (-1, 0, 1), x
    return int(z)

# d = maximum core degree. H is a lower bound on R(B)-rad(B).
# Extending a center-to-root route one step toward the root if necessary
# shows that attaching a length-two arm increases radius by at most one.
# Any batch of short leaves also increases radius by at most one.
#
# For original site degree k, k*(1/sqrt(k)-1/sqrt(k+1)) <
# 1/(2*sqrt(k+1)). Every original neighbor has degree >=2.
# T lower-bounds the gain for a length-two arm; J lower-bounds the
# gain for the FIRST short leaf, even at the long arm's root.
# All further leaf additions strictly increase R.
def T(d):
    return 1/sqrt(2) + 1/(2*sqrt(2*(d+1)))
def J(d):
    return (1-1/(2*sqrt(2)))/sqrt(d+2)
def margins(H,d):
    return dict(bare=H, short=H+J(d)-1, long=H+T(d)-1,
                mixed=H+T(d)+J(d)-2)

# A spanning tree extending all d edges at a maximum-degree vertex has
# >=d leaves, giving 2*rad <= n-d+2. Regular cores have R=n/2.
# Cubic cores have even order, so the half-unit bound rounds up to 1.
for d in (3,4):
    m = margins(Z(1),d)
    assert all(sg(y) >= 0 for y in m.values())
    print("Regular degree",d,"weakest certified margin:",
          min(m.values(),key=lambda y: float(y)))
assert sg(s.Rational(3,2)+1/sqrt(2)-2) > 0  # d>=5: H >= 3/2

# Cycles: if short leaves raise radius, an even cycle needs every site
# marked (unique antipodes); an odd cycle needs >=2 marks (no single
# vertex is farthest from itself). Every mark at a distinct cycle
# site still has its two original neighbors of degree >=2.
j2 = (1-1/(2*sqrt(2)))/sqrt(3)
assert sg(4*j2-1)>0 and sg(2*j2-s.Rational(1,2))>0
# For n>=4 the long root itself still has eccentricity rad(B) before
# the short leaves. For C3 it has eccentricity <=2 even after marking.
assert sg(T(2)+J(2)-1)>0 and sg(s.Rational(3,2)+T(2)-2)>0

# Nonregular biregular core: part sizes a<b, respective degrees d>e>=2.
# R=sqrt(a*b). To see rad<=a, connect all a vertices via <=a-1 common
# neighbors using a tree in their distance-two auxiliary graph. The
# resulting connected subgraph has order <=2a-1, radius <=a-1, and
# dominates the omitted vertices.
#
# H>=4/3 is enough in all four cases, since T>1/sqrt(2)>2/3.
# Conversely, R-rad<4/3 forces sqrt(a*b)-a<4/3. Squaring gives
# t=b-a < 8/3+16/(9a) < 4 and (sqrt(b)-sqrt(a))^2 < 16/(9a).
# The maximum-degree tree bound now implies
# d < 2 + 8/3 + 16/(9a) < 6. Finally a*(d-e)=t*e.
assert sg(1/sqrt(2)-s.Rational(2,3))>0
unresolved = {}
params = 0
for d in range(3,6):
    for e in range(2,d):
        for t in range(1,4):
            a,rem = divmod(t*e,d-e)
            b = a+t
            if rem or a<e or b<d:
                continue
            params += 1
            rmax = min(a,(a+b-d+2)//2)
            if a==e:
                rmax = 2  # incidence degrees force K_{a,b}
            H = sqrt(a*b)-rmax
            bad = [k for k,y in margins(H,d).items() if sg(y)<0]
            if bad:
                unresolved[a,b,d,e] = bad
print("Feasible small parameter tuples:",params)
print("Tuples and arm types needing actual graphs:",unresolved,flush=True)

# Exact degree-product sums, with integer-square-root enclosures.
Q=10**22
@lru_cache(None)
def bounds(p):
    a=isqrt(Q*Q//p)
    return a,a+(a*a*p!=Q*Q)
def exact(c):
    return s.simplify(sum(k/sqrt(p) for p,k in c.items() if k))
def cmp(c,b):
    v=c.copy()
    v.subtract(b)
    lo=hi=0
    for p,k in v.items():
        l,h=bounds(p)
        lo+=k*(l if k>=0 else h)
        hi+=k*(h if k>=0 else l)
    return 1 if lo>0 else -1 if hi<0 else 0 if lo==hi==0 else sg(exact(v))

for (a,b,d,e),types in unresolved.items():
    assert a==e and b==d, ("requires a noncomplete-core enumeration",a,b,d,e)
    B=nx.complete_bipartite_graph(a,b)
    n=len(B)
    best=obj=None
    count=0
    for x in [None,*B]:
        for mask in range(1<<n):
            typ=("bare" if not mask else "short") if x is None else (
                "long" if not mask else "mixed")
            if typ not in types:
                continue
            G=B.copy()
            if x is not None:
                nx.add_path(G,[x,n,n+1])
            base=len(G)
            marks=[i for i in B if mask>>i&1]
            G.add_edges_from((i,base+j) for j,i in enumerate(marks))
            ecc=nx.eccentricity(G)
            pairs=Counter(tuple(sorted((G.degree(u),G.degree(v)))) for u,v in G.edges())
            gap=Counter()
            for (p,q),k in pairs.items():
                gap[p*q]+=k
            gap[1]-=min(ecc.values())
            assert cmp(gap,Counter())>=0, (a,b,x,marks,pairs,ecc)
            count+=1
            if best is None or cmp(gap,best)<0:
                best,obj=gap,(x,marks,sorted(pairs.items()),sorted(ecc.items()))
    print("K", (a,b), "remaining placements:",count,"least exact gap:",exact(best))
    print("long root, short marks, degree pairs, eccentricities:",obj)
```
