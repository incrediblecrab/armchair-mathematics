```python
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

# Sharpen the C6-free bound by counting four-vertex paths. For a middle
# edge a-b, forbid the turn u-a-b if u,b have >=3 common neighbors.
# The same rule applies at b. In a C6-free graph:
# (i) at most one turn is forbidden at each end of a middle edge;
# (ii) at most ONE end of that edge has a forbidden turn.
# For (i), two partners u1,u2 give u1-c1-b-c2-u2-a-u1 by choosing
# distinct common neighbors c1,c2 other than a. For (ii), forbidden
# turns u-a-b and a-b-v give u-c-b-v-w-a-u, choosing c != a,v and
# w != b,u. The code checks these and the endpoint multiplicity bound.
def reps(a, b, c):
    return (a and b and c and min((a|b).bit_count(), (a|c).bit_count(),
                                  (b|c).bit_count()) >= 2 and (a|b|c).bit_count() >= 3)

checked = 0
for rows in product(range(16), repeat=4):
    if any(reps(a&b, b&c, c&a) for a,b,c in combinations(rows,3)):
        continue
    cols = tuple(sum(((row >> j) & 1) << i for i,row in enumerate(rows)) for j in range(4))
    mult = [[0]*4 for _ in range(4)]
    predicted = 0
    for b,a in product(range(4), repeat=2):
        if not (rows[b] >> a & 1):
            continue
        us = [u for u in range(4) if u != b and rows[u] >> a & 1]
        vs = [v for v in range(4) if v != a and rows[b] >> v & 1]
        fu = [u for u in us if (rows[u] & rows[b]).bit_count() >= 3]
        fv = [v for v in vs if (cols[a] & cols[v]).bit_count() >= 3]
        assert len(fu) + len(fv) <= 1
        predicted += (len(us)-len(fu)) * (len(vs)-len(fv))
        for u,v in product(us,vs):
            if u not in fu and v not in fv:
                mult[u][v] += 1
    assert predicted == sum(map(sum,mult))
    # For fixed endpoints the middle edges form a star: disjoint middle
    # edges give a C6. Three arms force a forbidden turn, as do two arms
    # when the endpoints are adjacent (the endpoint edge adds a neighbor).
    assert all(mult[u][v] <= 2-((rows[u]>>v)&1) for u,v in product(range(4),repeat=2))
    checked += 1
print("Restricted path and flag checks on all C6-free labeled 4x4 graphs:",checked)

# Suppose r>=29 and the aligned graph has average degree >=6r/35
# (the previous exact tournament certificate). Peel degree <=2: the
# average cannot fall, since it is >4. In the core write n,e,D=2e/n.
# Each incidence of degree d contributes d-1 choices to extend a middle
# edge, or d-2 if flagged. There are at most e flagged incidences.
# Certify d-k >= X_k * 5^(1 - (174/35)/d) using integer powers.
X = {1:F(15,4), 2:F(20,7)}
for k,x in X.items():
    for d in range(3,21):
        t = 35*d
        assert ((d-k)*x.denominator)**t * 5**max(174-t,0) >= x.numerator**t * 5**max(t-174,0)
    assert 21-k >= 5*x  # covers every d>=21
# Multiply over incidences. The exponent of 5 is 2e-(174/35)n >= 0.
# AM-GM over the e middle edges gives P/e >= X1*X2 for the restricted
# paths P. The endpoint bound gives P+e <= 2|L||R| <= n^2/2.
xy = X[1]*X[2]
assert X[1] >= X[2] and (1+xy)*F(6,35)>2
print("P/e lower bound:",xy,"; n/r >=", (1+xy)*F(6,35),
      "> 2: every regular (5,r,3) host has a pivot splice for r>=29.")

# Simplify the order-three certificate: find the minimum expected number
# of sources+sinks over every five-orbit configuration NOT forcing a
# splice by the verified shift-size test. This statistic transfers to any
# number of free 3-orbits per class without another profile LP.
edges = list(combinations(range(5),2))
cycles = [(0,*p) for p in permutations(range(1,5))]
bad_scores = Counter()
for lo in range(0,4**10,8192):
    nums = np.arange(lo,lo+8192,dtype=np.uint32)
    W = np.zeros((len(nums),5,5),dtype=np.int16)
    for k,(i,j) in enumerate(edges):
        w = ((nums >> (2*k)) & 3).astype(np.int16)
        W[:,i,j], W[:,j,i] = w,3-w
    good = np.zeros(len(nums),dtype=bool)
    for p in cycles:
        w = W[:,p,p[1:]+p[:1]]
        big = w >= 2
        good |= ((w.min(axis=1)>0) &
                 (big & np.roll(big,1,axis=1)).any(axis=1) &
                 ((w.max(axis=1)==3) | (big.sum(axis=1)>=4)))
    wb = W[~good]
    if len(wb):
        num = sum(z.prod(axis=1)+(3-z).prod(axis=1)
                  for i in range(5) for z in [np.delete(wb[:,i,:],i,axis=1)])
        ks,ns = np.unique(num,return_counts=True)
        bad_scores.update(dict(zip(map(int,ks),map(int,ns))))
beta = F(min(bad_scores),81)
print("Bad orbit configurations, minimum source+sink mean, multiplicity:",
      sum(bad_scores.values()),beta,bad_scores[min(bad_scores)])
# Given one orbit in each class, choose one copy in each independently.
# For each vertex the four conditional arc probabilities are w/3.
# Unconditionally this samples a uniform host transversal, so its mean
# source+sink count is <=5/8 by regularity and AM-GM. Thus beta>5/8
# forces a good choice of orbits, with three disjoint translated paths.
assert beta > F(5,8)
print("All regular 5-partite hosts with a free class-preserving order-3 automorphism:",
      "certified for every r divisible by 3; good orbit fraction >=",1-F(5,8)/beta)
r = 9
q = F(10*(r//2)**2*((r+1)//2)**2,r**4)
badmax = (3**5*q/beta).__floor__()
print("At r=9, certified good orbit transversals out of 243:",243-badmax,
      "; integer-profile source+sink upper bound:",q)
```
