```python
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from math import factorial, prod
import numpy as np

# Ordered heavy labels, translated so the first is zero. At each new
# independent direction choose the next basis vector and record its orbit size.
heavy = Counter()
def extend(H, d, multiplicity):
    if len(H) == 4:
        lengths = set()
        for c in product(range(3), repeat=4):
            t = sum(c)
            if t and t % 3 == 0 and all(
                sum(c[i]*H[i][j] for i in range(4)) % 3 == 0 for j in range(3)
            ):
                lengths.add(t)
        assert bool(lengths) == (d < 3)
        heavy[d, tuple(sorted(lengths))] += multiplicity
        return
    for v in product(range(3), repeat=d):
        extend(H+[v+(0,)*(3-d)], d, multiplicity)
    extend(H+[tuple(int(j == d) for j in range(3))], d+1, multiplicity*(243-3**d))
extend([(0,0,0)], 0, 1)
assert sum(heavy.values()) == 243**3
print("heavy affine rank, positive zero lengths among eight packets, ordered count fixing first label:",
      sorted(heavy.items()), flush=True)

F = np.array(list(product(range(3),repeat=2)), dtype=np.int16)
gl = [tuple(3*((a*int(x)+b*int(y))%3)+(c*int(x)+d*int(y))%3 for x,y in F)
      for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3]
bits = ((np.arange(1,512)[:,None] >> np.arange(9)) & 1).astype(np.int8)
sizes = bits.sum(axis=1)
hashweights = np.random.default_rng(907451).bit_generator.random_raw(511)
digits = {}

def placements(Q):
    if Q.count(0) >= 2:
        return
    q = F[list(Q)]
    mask = ((bits @ q)%3 == 0).all(axis=1)
    U, target = bits[mask], 9-sizes[mask]
    piv = []
    for j,(x,y) in enumerate(q):
        if (x or y) and (not piv or (len(piv)==1 and
            (q[piv[0],0]*y-q[piv[0],1]*x)%3)):
            piv.append(j)
    free = [j for j in range(9) if Q[j] and j not in piv]
    n = len(free)
    if n not in digits:
        digits[n] = ((np.arange(3**n)[:,None]//(3**np.arange(n)))%3).astype(np.int8)
    A = np.ones((3**n,9),dtype=np.int8)
    A[:,free] = digits[n]
    lo, hi = np.maximum(0,target-6), np.minimum(2,target)
    strict = (lo>0)|(hi<2)
    if strict.any():
        w = (-(A @ U[strict].T))%3
        A = A[((lo[strict]<=w)&(w<=hi[strict])).all(axis=1)]
    if not len(A):
        return
    W = (-(A @ U.T))%3
    if np.any(4*W.max(axis=0)<target) or np.any(4*W.min(axis=0)>target):
        return
    h = W.astype(np.uint64) @ hashweights[mask]
    goal = np.dot(target.astype(np.uint64),hashweights[mask])
    i,j = np.triu_indices(len(A))
    hp = h[i]+h[j]
    order = np.argsort(hp)
    hs = hp[order]
    want = goal-hs[::-1]
    left = np.searchsorted(hs,want)
    for z in np.flatnonzero((left<len(hs)) & (hs[np.minimum(left,len(hs)-1)]==want)):
        p = order[len(hs)-1-z]
        for s in order[left[z]:np.searchsorted(hs,want[z],side='right')]:
            if j[p]<=i[s]:
                rr = [i[p],j[p],i[s],j[s]]
                if np.array_equal(W[rr].sum(axis=0),target) and np.all(A[rr].sum(axis=0)%3==1):
                    yield A[rr].astype(np.int16)

# A surviving placement has its four heavy columns fixed as the first four
# tagged basis vectors. Its entire equivalence group is (A,q) -> (P A + L q,g q)
# with a heavy permutation P, g in GL(2,3), and each column of L of digit sum 0 mod 3.
weights = np.array(list(permutations((27,9,3,1))), dtype=np.int16)
def key(q,A):
    rows = np.sort(81*q + weights @ A,axis=1)
    return min(map(tuple,rows.tolist()))

def index(v):
    return int(3*(v[0]%3)+(v[1]%3))

seen, summary = set(), []
class_total = raw_total = labeled_total = 0
for Q in combinations_with_replacement(range(9),9):
    if Q in seen:
        continue
    orbit = {tuple(sorted(g[x] for x in Q)) for g in gl}
    seen.update(orbit)
    q = np.array(Q,dtype=np.int16)
    reps, raw, ordered = {}, 0, 0
    for A in placements(Q):
        reps[key(q,A)] = A
        raw += 1
        ordered += factorial(4)//prod(factorial(k) for k in Counter(map(tuple,A.tolist())).values())
    if not raw:
        continue
    p0 = next(x for x in Q if x)
    p1 = next(x for x in Q if x and x not in (p0,index(-F[p0])))
    coord = {index(i*F[p0]+j*F[p1]): (i,j) for i,j in product(range(3),repeat=2)}
    assert len(coord)==9
    transforms = []
    for g in gl:
        z = np.array([g[x] for x in Q],dtype=np.int16)
        if tuple(sorted(z))!=Q:
            continue
        c0,c1 = np.array([coord[int(x)] for x in z],dtype=np.int16).T
        for a,b in product(np.flatnonzero(z==p0),np.flatnonzero(z==p1)):
            transforms.append((z,c0,c1,a,b))
    todo, classes = set(reps), 0
    while todo:
        k = min(todo)
        A = reps[k]
        equivalent = {key(z,(A+(1-A[:,a,None])*c0+(1-A[:,b,None])*c1)%3)
                      for z,c0,c1,a,b in transforms}
        assert k in equivalent and equivalent <= todo
        todo -= equivalent
        classes += 1
    # Undo the two pivot shears, quotient multiset sorting and GL(2,3).
    qorders = factorial(9)//prod(factorial(k) for k in Counter(Q).values())
    labeled_total += ordered * 27**2 * qorders * len(orbit)
    raw_total += raw
    class_total += classes
    summary.append((''.join(map(str,Q)),raw,classes))
assert len(seen)==24310 and len(summary)==30 and raw_total==1520
print("quotient shape / normalized row multisets / affine classes (heavy and light labels separately unordered):")
for row in summary:
    print(*row)
print("total affine classes:", class_total)
print("ordered surviving light placements for ONE FIXED ordered independent heavy frame:",
      labeled_total, "out of", 243**9)
print("ordered surviving thirteen-label projections overall:",
      labeled_total*243*242*240*234, "out of", 243**13)
```
