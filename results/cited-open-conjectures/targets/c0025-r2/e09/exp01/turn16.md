```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import lcm

# J3 on conjugates of P=<3A>. Determine the actual zero classes,
# including whether the extension N(P)/C(P) supplies orders 8 and 10.
G = 50_232_960
C, P = 1080, 3
N = 2*C  # 3A and its inverse are conjugate: same centralizer type

# For a fixed order-5 element x, count order-3 elements commuting
# with x. The count is constant: the Sylow 5-subgroups are cyclic
# of order 5 and conjugate. Counting pairs by their product gives:
roots = F(2,15)/F(1,15)  # mass(order 15)/mass(order 5), turn 3
assert roots == 2
# These two elements generate a unique 3A line: C(3B) is a 3-group.
# Every order-10 element commutes with its 5-part and consequently
# normalizes that unique line. In particular N/P contains order 10.
print("3A lines fixed by each 5-element:", roots//2)

# C/P=A6. If N/P did not embed in Aut(A6), it would be A6 x C2,
# since A6 is centerless. The preimage of this central C2 would
# be normal S3 (the outer coset inverts P). All automorphisms of
# S3 are inner, so N would split as S3 x A6. This is impossible:
# an involution in S3 would centralize A6 but 360 does not divide
# the ambient involution centralizer order 1920.
assert 1920 % 360 != 0

# Enumerate the three actual index-two overgroups of A6 in
# Aut(A6)=PΓL2(9) and identify which one contains order 10.
def add(x,y):
    return (x%3+y%3)%3 + 3*((x//3+y//3)%3)
def neg(x):
    return (-x%3) + 3*((-(x//3))%3)
def mul(x,y):
    a,b,c,d = x%3,x//3,y%3,y//3
    return (a*c-b*d)%3 + 3*((a*d+b*c)%3)
inv = {x:next(y for y in range(1,9) if mul(x,y)==1) for x in range(1,9)}
sq = {mul(x,x) for x in inv}
def order(p):
    seen=set()
    n=1
    for i in range(len(p)):
        if i not in seen:
            j,k=i,0
            while j not in seen:
                seen.add(j)
                j,k=p[j],k+1
            n=lcm(n,k)
    return n

hist = Counter()
for a,b,c,d in product(range(9),repeat=4):
    if next((x for x in (a,b,c,d) if x),0) != 1:
        continue
    det=add(mul(a,d),neg(mul(b,c)))
    if not det:
        continue
    for f in (0,1):
        p=[]
        for x in range(10):
            if x==9:
                u,v=a,c
            else:
                y=mul(mul(x,x),x) if f else x
                u,v=add(mul(a,y),b),add(mul(c,y),d)
            p.append(mul(u,inv[v]) if v else 9)
        assert len(set(p)) == 10
        hist[int(det not in sq),f,order(p)] += 1

rows=[]
for r,s in ((1,0),(0,1),(1,1)):
    sub=Counter()
    for (d,f,n),k in hist.items():
        if (r*d+s*f)%2==0:
            sub[n]+=k
    assert sum(sub.values())==720
    rows.append((sub[8],sub[10]))
    print("index-two kernel", (r,s), "#order 8, #order 10:", rows[-1])
assert len([a for a,b in rows if b])==1 and all(a for a,b in rows if b)

# The resulting order 8 lifts through the odd kernel P. Thus all
# classes of orders 2,4,8 meet N (one ambient class per order).
# Orders 5,10 fix the unique line above. Orders 6,12,15 centralize
# their 3-part, which must be 3A since C(3B) has odd 3-power order.
# 3B also fixes a 3A line: C(3B) is an entire Sylow 3-subgroup,
# and hence contains a conjugate of a 3A element.
#
# Conversely 17,19 do not divide |N|. Every 9-element in N would
# be in C; it would project to order 3 in A6. Such an image is
# conjugate to its inverse, so its lift y is conjugate in C to
# y^-1 z for z in P. Cubing contradicts centrality of 1 != y^3 in P.
miss={9:F(1,9),17:F(2,17),19:F(2,19)}
s=sum(miss.values())
D=G*s
assert D.denominator==1 and 325*D>89*G
print("J3 / N(<3A>), index",G//N,
      "complete zeros: all and only classes of orders",sorted(miss),
      "exact D",D,"delta",s,"325D-89|G|",325*D-89*G)
```
