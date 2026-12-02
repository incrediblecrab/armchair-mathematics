```python
from math import comb
import sympy as sp

t = sp.symbols("t")
rows = {
    "K7 dual k4": (133971,167654754,8095575240,60540265291,82405996345-32000,10539369413),
    "matching dual p2": (59400,57596693,2546635038,18097618171,23773500927,2959034398),
    "star dual p2": (48709,45227543,1973926235,13933036144,18225247518,2261894412),
    "matching dual p3": (258186,265253116,11912624948,85191485406,112195494673,13972851696),
    "star dual p3": (206625,199973428,8797266831,62138747702,81109302894,10030723255),
    "matching dual p4": (648380,715670524,32977973913,239444092263,318761476342,40033377861),
    "star dual p4": (499993,520378292,23465966872,168084186455,221505831474,27590699335),
    "missing-edge lift k2": (37863,46921095,2262038815,16941241540,23129347897,2969708403),
}
middle_H = (712273988121,214071183348,164967333690,1006398033430,
            735077361335,2824040690823,1984979297129,199410647863)
intervals = {}
for (name,g),h5 in zip(rows.items(),middle_H,strict=True):
    assert sum(a*comb(10-2*i,5-i) for i,a in enumerate(g)) == h5
    G = sp.Poly.from_list(g[::-1],t,domain=sp.ZZ)
    iso = G.intervals(eps=sp.Rational(1,10**10))
    assert len(iso)==5 and all(m==1 and hi<0 for (lo,hi),m in iso)
    intervals[name] = [ab for ab,m in iso]

def scaled(g,d):
    return sum(a*(-1)**i*d**(5-i) for i,a in enumerate(g))

# The admissible common j-th cut is in (max alpha_j, min alpha_{j+1}).
for j in (3,4):
    lower = max(rows,key=lambda name: intervals[name][j-1][0])
    upper = min(rows,key=lambda name: intervals[name][j][1])
    a,b = intervals[lower][j-1]
    c,e = intervals[upper][j]
    assert all(intervals[k][j-1][1]<a for k in rows if k!=lower)
    assert all(intervals[k][j][0]>e for k in rows if k!=upper)
    assert b<c
    first = int(sp.floor(-1/a))+1
    last = int(sp.ceiling(-1/e))-1
    assert -1/b < first and last < -1/c
    print("cut",j,"max alpha_j:",lower,(a,b),"min alpha_(j+1):",upper,(c,e))
    print("all integer denominators of common cuts -1/d:",first,"through",last)

for label,ds in (("cographic",(1,2,7,35)),("attachment",(1,2,9,48)),
                 ("theta/rigidity",(1,2,10,59))):
    scores = [[s*scaled(g,d) for g in rows.values()] for s,d in zip((1,-1,1,-1),ds)]
    print(label,ds,"minimum signed d^5 G(-1/d):",[min(z) for z in scores],
          "passing rows per cut:",[sum(v>0 for v in z) for z in scores])
```
