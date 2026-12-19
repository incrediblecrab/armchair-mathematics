```python
from collections import defaultdict, Counter
from itertools import combinations, product
from math import gcd
import sympy as s

P = [(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),(-2,1),
     (-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5),(-3,-3),(3,3),(-3,3),(3,-3)]
D = defaultdict(list)
for i,j in combinations(range(18),2):
    x,y = (P[j][h]-P[i][h] for h in (0,1))
    g = gcd(x,y)
    if (x,y) < (0,0):
        i,j,x,y = j,i,-x,-y
    D[x//g,y//g].append((i,j,g))

U,V,Y,Z,H,K,A,B = s.symbols('U V Y Z H K A B')
L = [K,H,Z,Y,Z,V,Y,Y,U,Z,Y,Z,H,K,A,A,B,B]
W,C = [],[]
unequal = set()
for cs in D.values():
    if len(cs) != 2:
        continue
    (i,j,g),(k,l,t) = sorted(cs,key=lambda e:e[2])
    w,c = [0]*18,[0]*18
    for p,v,z in ((i,t,-t),(j,t,t),(k,-g,g),(l,-g,-g)):
        w[p] += v
        c[p] += z
    W.append(w)
    C.append(c)
    if g == t:
        assert {L[i],L[j]} == {L[k],L[l]}
    else:
        assert (g,t) == (1,2)
        unequal.add((frozenset((L[i],L[j])),frozenset((L[k],L[l]))))
assert unequal == {(frozenset((U,Y)),frozenset((H,V))),
                   (frozenset((V,Z)),frozenset((K,U)))}
WK = s.Matrix.hstack(*s.Matrix(W).nullspace())
assert all(WK.row(i)==WK.row(j) for i,j in combinations(range(18),2) if L[i]==L[j])
for pin in (0,1,12):
    C.append([int(i==pin) for i in range(18)])
CK = s.Matrix.hstack(*s.Matrix(C).nullspace())
opp = {i:P.index((-x,-y)) for i,(x,y) in enumerate(P) if (-x,-y) in P}
assert set(range(18))-opp.keys() == {5,8}
assert all(CK.row(i)==-CK.row(j) and L[i]==L[j] for i,j in opp.items())
assert CK.row(7)-CK.row(5) == CK.row(10)
print("Pinned midpoint kernel certifies a symmetric 16-column core and c7-c5=c10.")
print("Equal U,V: exceptional bands reflect in their common midpoint E;",
      "normal E cross any nonparallel core point gives symmetric levels including zero.")

def cases(a,b,c,d):
    for eq,p,q in ((c-d,2*c,2),(c-2,4,d),(d-2,4,c)):
        for v,w in ((a,b),(b,a)):
            yield (eq,p-2*v,q-2*w)

xs = (U,V,Y,Z,H,K)
branches = set()
for e,f in product(cases(U,Y,H,V),cases(V,Z,K,U)):
    for forms in s.linsolve(e+f,xs):
        if any(v.is_number and (v < 1 or v.is_integer is False) for v in forms):
            continue
        diff = s.expand(forms[0]-forms[1])
        if diff.is_Integer and int(diff)%2:
            continue
        branches.add(forms)
tags = Counter()
for u,v,y,z,h,k in branches:
    if u==v:
        tags["equal"] += 1
    elif (u,v,z,h,k)==(2,2*y,2,2,4*y):
        tags["V=2q, Y=q"] += 1
    else:
        assert (v,u,y,k,h)==(2,2*z,2,2,4*z)
        tags["reflected"] += 1
refl = [P.index((x,-y)) for x,y in P]
swap = {U:V,V:U,Y:Z,Z:Y,H:K,K:H,A:B,B:A}
assert all(L[refl[i]]==swap[L[i]] for i in range(18))
print("36 carry/matching combinations; distinct surviving forms classified:",dict(tags))

# For slope s above d=(1,-2), project each base line's height bands by
# subtracting r*s at displacement r*d. Mirrored base lines have equal losses.
d = (1,-2)
lines = defaultdict(set)
for i,(x,y) in enumerate(P):
    lines[y+2*x].add(i)
groups = {frozenset(v) for v in lines.values() if len(v)>1}
assert groups == {frozenset(v) for v in [(1,9),(12,4),(3,10),(16,7,5),(17,6)]}
assert {opp[i] for i in (1,9)} == {12,4}
assert {opp[i] for i in (16,7)} == {17,6}
for i,j,g in [(16,7,1),(7,5,1),(10,3,2)]:
    assert tuple(P[j][v]-P[i][v] for v in (0,1)) == tuple(g*a for a in d)
print("Uncancelled losses: intersection of bands 10,3; plus 5 intersect (7 union 16).")

# For V=2q and Y=q, put h=s+c10+q/2. Relative to the start of
# band 5, the three discrete intervals start at 0,h,2h+b.
# The difference of starts on the central pair 10,3 is q-2h.
r = s.symbols("r",integer=True,nonnegative=True)
q = 1+r
lo,hi,mid = 1-q,2*q-1,s.Rational(1,2)
def E(x): return s.expand(x)
assert E(q-2*lo-q).is_nonnegative and E(-(q-2*hi)-q).is_nonnegative
assert E(lo+q-1)==0 and E(hi-(2*q-1))==0
assert E(q-2*mid)==q-1
for h in (lo,hi,mid):
    print("q=r+1; h, central displacement, band 7 endpoints, band 16 shift:",
          tuple(map(E,(h,q-2*h,h,h+q-1,2*h))))

# At lo and hi, central loss is zero, band 7 meets 5 exactly once.
# Avoiding odd loss requires band 16 meet 5 at BOTH. This forces b integral,
# and, writing m=L16, b+m >= 1-2*lo and b <= 2q-1-2*hi.
bmax, bmmin = E(2*q-1-2*hi), E(1-2*lo)
startmax, endmin = E(2*mid+bmax), E(2*mid+bmmin-1)
assert (-startmax).is_nonnegative and E(endmin-(2*q-1)).is_nonnegative
print("b <=", bmax, "; b+m >=", bmmin)
print("At h=1/2 integral band 16 starts <=",startmax,"and ends >=",endmin,
      "so covers all 2q heights of 5; band 7 misses; central loss = 1.")
print("All unbounded branches excluded: zero all-even survivors.")
```
