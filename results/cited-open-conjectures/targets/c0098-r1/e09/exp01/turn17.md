```python
from collections import Counter
from itertools import combinations, product

p = 37
def direction(P, Q):
    dx, dy = ((v-u) % p for u,v in zip(P,Q))
    assert dx or dy
    return (1, dy*pow(dx,-1,p) % p) if dx else (0,1)

# Independently verify the only planar-capacity fact needed to discard
# the 18 height witnesses. Normalize axis points to 0,1,a and fix one
# off-axis point at (0,1) by an affine map fixing the axis pointwise.
maxima = Counter()
for a in range(2,37):
    axis = [(0,0),(1,0),(a,0)]
    mark = (0,1)
    D = {direction(P,mark) for P in axis}
    axial = (1,0)
    assert len(D)==3 and axial not in D
    eligible = [(x,y) for y in range(1,37) for x in range(37)
                if {direction(P,(x,y)) for P in axis} <= D]
    assert mark in eligible
    others = sorted(set(eligible)-{mark})
    best = 1
    for m in range(1,len(others)+1):
        for S in combinations(others,m):
            points = axis+[mark,*S]
            if any(direction(P,Q) not in D|{axial} for P,Q in combinations(points,2)):
                continue
            if any(len({direction(P,Q) for P,Q in combinations(T,2)})==1
                   for T in combinations(points,4)):
                continue
            best = m+1
    maxima[best] += 1
print("C_A(3) distribution for all axes {0,1,a}, a=2..36:", sorted(maxima.items()))
assert max(maxima)==2

# Certificate for the gap between the pairwise bound and the coupled count.
V = ((1,0),(0,1),(-1,-1))
H = [sorted(pow(2,u+3*t,37) for t in range(n)) for u,n in ((0,10),(0,12),(2,12))]
points = [[(h*x%37,h*y%37) for h in hs] for hs,(x,y) in zip(H,V)]
rays = {direction((0,0),v) for v in V}
D = []
for i,j in combinations(range(3),2):
    ds = {direction(P,Q) for P,Q in product(points[i],points[j])}
    D.append(ds-rays)
    print("rays",i+1,j+1,"full",len(ds),"external",len(ds-rays),
          "negatives occur",any((a+b)%37==0 for a,b in product(H[i],H[j])))
print("pairwise external intersections", [len(a&b) for a,b in combinations(D,2)],
      "triple",len(set.intersection(*D)),"union",len(set.union(*D)))
assert len(set.union(*D))==25

raw_budgets = [
 [204,481,947,977,564,258,97,30,7,1],
 [123,237,411,227,66,12,1],
 [67,115,122,30,2],
 [31,25,10,0],[11,2,0],[2,0]]
raw_profiles = [
 [45498,4274428,150261811,1661963510,3393992664,3648933451,351294170,18726959,454351,544],
 [11400,578278,17781327,78601157,7600137,687361,101],
 [2931,27990,289857,98418,27],[689,1084,113,0],[182,32,0],[28,0]]
cut_budgets = [
 [69,330,866,835,485,249,96,29,6,0],[62,166,392,213,65,11,0],
 [33,95,121,29,1],[11,9,3,0],[6,0,0],[0,0]]
cut_profiles = [
 [24215,3356901,117238676,1167251649,1629690746,1211339520,59128649,1477224,13799,0],
 [4498,432982,15243576,59273203,2561325,80396,0],
 [812,16556,268474,95757,1],[151,48,8,0],[27,0,0],[0,0]]
for name,table in (("standalone budgets",raw_budgets),("standalone profiles",raw_profiles),
                   ("inherited+profile budgets",cut_budgets),("inherited+profile profiles",cut_profiles)):
    print(name, "sum",sum(map(sum,table)),"r3",sum(row[0] for row in table),
          "r>=4",sum(sum(row[1:]) for row in table))
```
