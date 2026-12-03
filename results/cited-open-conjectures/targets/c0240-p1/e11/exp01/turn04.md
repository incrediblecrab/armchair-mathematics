```python
from collections import Counter
from itertools import combinations, product
from math import comb, gcd

# Audit the passage to arbitrary ambient orders, independently of the
# proposed torsion specialization. Work in the open simplex
# 0 < a_1/Q < ... < a_q/Q < 1 and retain the integer carry of each equality.
def dot(h, x):
    return sum(a*b for a, b in zip(h, x))

def det(M):
    if len(M) == 1:
        return M[0][0]
    if len(M) == 2:
        (a,b),(c,d) = M
        return a*d-b*c
    (a,b,c),(d,e,f),(g,h,i) = M
    return a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)

def audit(q):
    planes = []
    for w in product(range(-3,4), repeat=q):
        if next((a for a in w if a), 0) <= 0:
            continue
        if max(sum(max(0,a) for a in w), sum(max(0,-a) for a in w)) > 3:
            continue
        vals = [sum(w[i:]) for i in range(q+1)]
        for c in range(min(vals)+1, max(vals)):
            if gcd(*w,c) == 1:
                planes.append((*w,-c))
    # Facet forms are x_1, x_2-x_1, ..., Q-x_q in homogeneous coordinates.
    facets = [tuple(int(j==i)-int(j==i-1) for j in range(q+1))
              for i in range(q+1)]
    vertices = set()
    for M in combinations(planes+facets,q):
        z = tuple((-1)**i * det(tuple(h[:i]+h[i+1:] for h in M))
                  for i in range(q+1))
        if not z[-1]:
            continue
        g = gcd(*z) * (1 if z[-1]>0 else -1)
        v = tuple(a//g for a in z)
        if 0 <= v[0] and all(a<=b for a,b in zip(v,v[1:])):
            vertices.add(v)
    V = sorted(vertices)
    def indices(seq, pred):
        return sum(1<<i for i,x in enumerate(seq) if pred(x))
    on = [indices(V,lambda v: dot(h,v)==0) for h in planes]
    inside = [indices(V,lambda v: dot(h,v)>0) for h in facets]

    # Rebuild the selected targets in exactly the order used in the sweep.
    T, sigs, cache = [], [], set()
    for P in range(q+1, 3**q+1):
        for a in combinations(range(1,P),q):
            v = (*a,P)
            s = indices(planes,lambda h: dot(h,v)==0)
            if s in cache:
                continue
            cache.add(s)
            if not any(s & u == s for u in sigs):
                T.append(v)
                sigs.append(s)
    assert len(T) == {1:3,2:49,3:3151}[q]
    target_on = [indices(sigs,lambda s: bool(s & (1<<i)))
                 for i in range(len(planes))]

    # A closed slice is the convex hull of its vertices. It meets the open
    # simplex iff, for each facet separately, some slice vertex is off it.
    # Every feasible system of equalities has a basis of at most q rows.
    seen = set()
    profile = Counter()
    for r in range(q+1):
        for J in combinations(range(len(planes)),r):
            vmask = (1<<len(V))-1
            for j in J:
                vmask &= on[j]
            if vmask in seen or not all(vmask & pos for pos in inside):
                continue
            seen.add(vmask)
            tmask = (1<<len(T))-1
            for j in J:
                tmask &= target_on[j]
            assert tmask, ("uncovered feasible flat",q,J)
            i = (tmask & -tmask).bit_length()-1
            # Verify not merely the basis, but every carry holding on this flat.
            assert all(vmask & ~vm or sigs[i] & (1<<j)
                       for j,vm in enumerate(on))
            P = T[i][-1]
            assert P <= (q-r+1)*3**r
            profile[r,P] += 1
    print("q, closed arrangement vertices, selected targets:",q,len(V),len(T))
    print("rank: (number of distinct feasible flats, largest minimum target Q)",
          {r:(sum(v for (k,p),v in profile.items() if k==r),
              max(p for k,p in profile if k==r)) for r in range(q+1)},flush=True)

for q in range(1,4):
    audit(q)

# Aggregate the printed exclusion tables; 'late' means not excluded by
# the initial anchor bounds. Columns indexed by target Q are in increasing order.
q3 = {
    4:[17,64,196,212,276,590,665,628,1065,648,830,1956,695,750,2046,584,454,1594,470,500,1066,250,56,1250],
    5:[44,60,400,260,644,728,1024,780,2380,806,1664,1868,1570,936,4056,728,780,1986,936,624,2448,240,104,1560],
    6:[17,54,101,180,253,360,547,540,705,558,684,1302,638,648,1314,504,416,1082,388,432,775,216,46,1080],
    7:[16,25,132,70,214,234,432,250,778,259,448,789,507,300,1300,234,325,535,300,200,796,100,34,500],
}
classes = {
    (4,2):(sum([5,7,10,24,15,27,30]),sum([5,5,8,19,9,17,16])),
    (5,1):(2,0), (5,2):(sum([12,36,24,120,60,144,120]),48),
    (6,1):(6,5), (6,2):(sum([11,39,53,97,87,152,142]),6),
    (7,1):(8,8), (7,2):(sum([12,36,36,120,45,144,120]),0),
    (8,1):(8,6), (8,2):(sum([5,6,10,21,15,22,30]),0),
    (9,1):(2,1), (10,0):(1,0),
}
classes.update({(m,3):(sum(v),15 if m==4 else 0) for m,v in q3.items()})
f = {(4,2):28,(4,3):496,(5,1):1,(5,2):200,(5,3):750,
     (6,1):15,(6,2):360,(6,3):648,(7,1):35,(7,2):294,(7,3):343,
     (8,1):28,(8,2):64,(9,1):9,(10,0):1}
totals = Counter()
for (m,q), (k,late) in sorted(classes.items()):
    Qs = set(range(1,3**q+1))
    if q:
        Qs.update(11*t for t in range(1,3**(q-1)+1))
    raw = f[m,q]*sum(comb(Q-1,q) for Q in Qs if Q>q)
    print("m q | fiber assignments, source templates, classes, anchor, late:",
          m,q,f[m,q],raw,k,k-late,late)
    totals.update(raw=raw,classes=k,anchor=k-late,late=late)
print("totals",dict(totals))
```
