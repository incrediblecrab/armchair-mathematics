```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Test the pivot splice on ALL regular r=9 hosts admitting a free, class-
# preserving automorphism T of order 3, not just Cayley orientations.
# Each class has three T-orbits. Between two orbits i,j let w_ij be the
# number of allowed shifts in Z3 for an arc i -> j. Then w_ji=3-w_ij.
# Each orbit has sum_j w_ij=18. No assumptions on the individual shifts.
sig = lambda p: min(tuple(sorted(p)), tuple(sorted(3-x for x in p)))
types = sorted({sig(p) for p in product(range(4), repeat=4)})
idx = {p:i for i,p in enumerate(types)}
lookup = np.array([idx[sig(tuple((b >> (2*i)) & 3 for i in range(4)))]
                   for b in range(256)], dtype=np.uint8)
h = len(types)
edges = list(combinations(range(5), 2))
cycles = [(0,*p) for p in permutations(range(1,5))]

# For two pivot copies x,Tx to complete the same path, the first and last
# edge-shift sets must each have size >=2. Intersecting either with its
# translate leaves respectively 1 or 3 choices when its size is 2 or 3.
# The other three shift sets retain all their choices. A 3-choice set or
# two 2-choice sets make their signed sum cover Z3. Check this criterion
# against every actual choice of five nonempty shift sets.
shiftsets = [frozenset(j for j in range(3) if m>>j & 1) for m in range(1,8)]
def can_splice(ss):
    a,b,c,d,e = ss
    return any(((s+t+u+v+w) % 3 == 0)
               for s,t,u,v,w in product([i for i in a if (i-1)%3 in a],
                                         b,c,d,[i for i in e if (i+1)%3 in e]))
forced_by_sizes = {}
for ss in product(shiftsets, repeat=5):
    ws = tuple(map(len,ss))
    forced_by_sizes[ws] = forced_by_sizes.get(ws,True) and can_splice(ss)
for ws,truth in forced_by_sizes.items():
    claim = min(ws[0],ws[-1]) >= 2 and (3 in ws or sum(x>=2 for x in ws)>=4)
    assert truth == claim
print("Exact fixed-pivot shift criterion checked on", 7**5, "patterns", flush=True)

# Enumerate all ten orbit-pair weights of a five-orbit transversal.
# A forced cyclic order yields an actual splice: translate the selected
# path by T,T^2. The three paths are disjoint, since they use one orbit in
# each nonpivot class and T acts freely there.
bad = Counter()
bad_labeled = 0
for start in range(0,4**10,8192):
    nums = np.arange(start,start+8192,dtype=np.uint32)
    W = np.zeros((len(nums),5,5), dtype=np.uint8)
    for k,(i,j) in enumerate(edges):
        w = ((nums >> (2*k)) & 3).astype(np.uint8)
        W[:,i,j], W[:,j,i] = w, 3-w
    good = np.zeros(len(nums),dtype=bool)
    for p in cycles:
        w = W[:,p,p[1:]+p[:1]]
        big = w >= 2
        good |= ((w.min(axis=1)>0) &
                 (big & np.roll(big,1,axis=1)).any(axis=1) &
                 ((w.max(axis=1)==3) | (big.sum(axis=1)>=4)))
    wb = W[~good]
    bad_labeled += len(wb)
    if not len(wb):
        continue
    ids = []
    for i in range(5):
        row = np.delete(wb[:,i,:],i,axis=1)
        ids.append(lookup[row.astype(int) @ np.array([1,4,16,64])])
    keys, counts = np.unique(np.sort(np.stack(ids,axis=1),axis=1),axis=0,return_counts=True)
    bad.update({tuple(map(int,k)):int(v) for k,v in zip(keys,counts)})
print("Five-orbit weight tournaments:",4**10,"not size-forced:",bad_labeled,
      "distinct bad signature multisets:",len(bad),flush=True)

# Sample one orbit uniformly per class. For each orbit, conditional on
# selecting it, enumerate all possible 4-class neighbor-weight profiles
# compatible with sum 18 and all 3^4 = 81 transversal choices. Find a
# separating vertex score between attainable expected signatures and bad
# transversal signatures. The float LP proposes a score, not a certificate.
oneclass = list(combinations_with_replacement(range(4),3))
profiles = set()
count = 0
for p in combinations_with_replacement(oneclass,4):
    if sum(map(sum,p)) != 18:
        continue
    count += 1
    v = [0]*h
    for z in product(*p):
        v[idx[sig(z)]] += 1
    profiles.add(tuple(v))
assert all(sum(v)==81 for v in profiles)
B = sorted({tuple(k.count(i) for i in range(h)) for k in bad})
P = sorted(profiles)
print("Regular orbit profiles:",count,"distinct distributions:",len(P),
      "signature dimension:",h,flush=True)
rows = np.vstack([np.column_stack([np.array(B),np.zeros(len(B))]),
                  np.column_stack([-np.array(P)/81,np.ones(len(P))])])
res = linprog([0]*h+[-1],A_ub=rows,b_ub=np.zeros(len(rows)),
              bounds=[(-1,1)]*h+[(None,None)],method="highs")
assert res.success
q = [Fraction(float(x)).limit_denominator(10**6) for x in res.x[:-1]]
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
top = max(dot(v,q) for v in B)
bottom = min(dot(v,q) for v in P)/81
print("Exact bad maximum score per 5 orbits:",str(top),
      "regular lower bound per 5 orbits:",str(5*bottom),
      "separation:",str(5*bottom-top))
if 5*bottom > top:
    print("ALL regular free-order-three hosts at (5,9,3) certified.",
          "Score:",[(s,str(y)) for s,y in zip(types,q) if y])
else:
    # Produce an EXACT common distribution certificate for the limitation
    # if one is found: mean of bad rows / 5 equals mean of regular rows / 81.
    A = np.block([[np.array(B).T/5,-np.array(P).T/81],
                  [np.ones((1,len(B))),np.zeros((1,len(P)))],
                  [np.zeros((1,len(B))),np.ones((1,len(P)))]])
    cert = linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=[0]*h+[1,1],
                   bounds=(0,None),method="highs")
    if cert.success:
        z = [(i,Fraction(float(x)).limit_denominator(10**7))
             for i,x in enumerate(cert.x) if x>1e-10]
        left = [(B[i],a) for i,a in z if i<len(B)]
        right = [(P[i-len(B)],a) for i,a in z if i>=len(B)]
        exact = (sum(a for _,a in left)==sum(a for _,a in right)==1 and
                 all(sum(a*v[j]/5 for v,a in left)==sum(a*v[j]/81 for v,a in right)
                     for j in range(h)))
        print("Exact convex-hull intersection:",exact,"support sizes:",len(left),len(right))
        if exact:
            print("Common mean signature:",[(types[j],str(sum(a*v[j]/5 for v,a in left)))
                  for j in range(h) if any(v[j] for v,a in left)])
```
