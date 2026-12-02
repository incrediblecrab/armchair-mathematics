```python
from itertools import combinations
from collections import Counter

p = 31

def budgets(r, left, low):
    if r == 0:
        yield ()
    else:
        for d in range(low, left//r + 1):
            for tail in budgets(r-1, left-d, d):
                yield (d,) + tail

def feasible(k, ds, caps):
    # For each attainable partial population, keep the smallest possible
    # largest score n_i+d_i. A larger score cannot help any future section.
    target = p-k
    if min(caps) < 1 or sum(caps) < target:
        return False
    states = {0: 0}
    for d, cap in sorted(zip(ds, caps), key=lambda t: t[1]):
        nxt = {}
        for total, high in states.items():
            for n in range(1, min(cap, target-total, 30+k-high-d)+1):
                m = max(high, d+n)
                if m < nxt.get(total+n, 100):
                    nxt[total+n] = m
        states = nxt
    return target in states

# Axis profiles retained at d=8, extended only as far as each survived.
profiles = {
    3: [(2,2,4,4,6,6,8,8,8), (1,3,3,4,6,6,7)],
    4: [(3,3,3,6,6,6,9,9)],
    5: [(1,5,5,5,5,5,5)],
    6: [(5,5,5,5)],
    7: []
}
counts = {}
for k in range(3,16):
    counts[k] = [0]*5
    for r in range(2, 30//k+1):
        for ds in budgets(r,30,k):
            E = 30-sum(ds)
            caps = [min(30-d-max(ds[:i]+ds[i+1:]), E+(r-2)*min(k,d-k+1))
                    for i,d in enumerate(ds)]
            if not feasible(k,ds,caps):
                continue
            counts[k][0] += 1
            for j,D in enumerate(range(8,12),1):
                if any(feasible(k, ds, [min(c,prof[d-k]) if d<=D and d-k<len(prof) else c
                                        for d,c in zip(ds,caps)])
                       for prof in profiles.get(k,())):
                    counts[k][j] += 1
print("k: survivors after pair cuts and after capacities through 8,9,10,11:", counts)
assert [counts[k][0] for k in range(3,8)] == [1146,376,122,34,7]
assert all(not counts[k][0] for k in range(8,16))
assert not any(row[-1] for row in counts.values())

# Calibrate the mixed-product encoding on the log's near-extremal 31-point
# example. Compare actual paper-normalized directions, not just cardinalities.
H = sorted({pow(a,3,p) for a in range(1,p)})
O = (0,0,0)
axis = [O]+[(a,0,0) for a in H]
Y = [(0,b,0) for b in H]
Z = [(0,0,c) for c in H]
S = axis+Y+Z
def canonical(v):
    a = pow(next(t for t in v if t%p), -1, p)
    return tuple(t*a % p for t in v)
def sec(P,Q):
    return canonical(tuple(y-x for x,y in zip(P,Q)))
mixed = {sec(y,z) for y in Y for z in Z}
product = {(0,c*pow(b,-1,p)%p) for b in H for c in H}
assert mixed == {canonical((u,-1,v)) for u,v in product}
all_dirs = {sec(a,b) for a,b in combinations(S,2)}
plane1 = {sec(a,b) for a,b in combinations(axis+Y,2)}
plane2 = {sec(a,b) for a,b in combinations(axis+Z,2)}
assert plane1 & plane2 == {(1,0,0)}
assert mixed.isdisjoint(plane1|plane2) and all_dirs == plane1|plane2|mixed
frame = (O,(1,0,0),(0,1,0),(0,0,1))
assert set(frame)<=set(S)
print("H, distinct points, frame determinant, nonaxial d1,d2, mixed, total directions:",
      H,len(set(S)),1,len(plane1)-1,len(plane2)-1,len(mixed),len(all_dirs))
```
