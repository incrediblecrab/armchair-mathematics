```python
from itertools import product, permutations
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Plane W is the kernel of the nonzero binary normal w.
VEC = range(1, 8)
B = np.array([[(v & w).bit_count() % 2 == 0 for w in VEC]
              for v in VEC], dtype=np.int64)
assert np.array_equal(B @ B.T, 2*np.eye(7, dtype=int) + np.ones((7, 7), dtype=int))

# GL(3,2) on plane normals; ordered b is never quotiented.
group = []
for i, j, k in permutations(VEC, 3):
    if i ^ j == k:
        continue
    group.append(tuple(((i if w & 1 else 0) ^ (j if w & 2 else 0) ^
                        (k if w & 4 else 0)) - 1 for w in VEC))
assert len(set(group)) == 168

def C2(x):
    return x*(x-1)//2

def C3(x):
    return x*(x-1)*(x-2)//6

all_b = np.array(list(product(range(5), repeat=7)), dtype=np.int64)
global_by_a = {}
for Q in range(6):
    aa = Q + all_b.sum(axis=1)
    ix = 4*all_b.max(axis=1) <= aa
    b, a = all_b[ix], aa[ix]
    c0 = b @ B
    cmin = np.column_stack([2*b[:, B[:, j] != 0].max(axis=1) for j in range(7)])
    vbase = a**3 + 8*(b**3).sum(axis=1)
    pbase = C3(a-1) + 8*C3(b).sum(axis=1)
    b2, bc2 = b*b, C2(b)

    seen, counts = set(), Counter()
    best = eqmax = hit = None
    for tup in product(range(Q+1), repeat=7):
        if tup in seen:
            continue
        t = np.array(tup, dtype=np.int64)
        delta = Q - B @ t
        if delta.min() < 0:
            continue
        orbit = {tuple(tup[j] for j in g) for g in group}
        seen.update(orbit)
        mult = len(orbit)
        counts["t_orbits"] += 1
        counts["labeled_t"] += mult

        # The floating solver only proposes a witness; acceptance is exact.
        lp = linprog(np.zeros(7), A_ub=-B.T, b_ub=-t, A_eq=np.ones((1,7)),
                     b_eq=[Q], bounds=(0, None), method="highs")
        assert lp.success, (Q, tup, lp.message)
        z = tuple(Fraction(float(x)).limit_denominator(10000) for x in lp.x)
        assert min(z) >= 0 and sum(z) == Q
        assert all(sum(z[i] for i in range(7) if B[i,j]) >= tup[j] for j in range(7))

        c = c0 + t
        keep = np.flatnonzero(((c >= cmin) & (2*c <= a[:,None])).all(axis=1))
        if not len(keep):
            continue
        cc = c[keep]
        V = vbase[keep] - 2*(cc**3).sum(axis=1) - 12*(b2[keep] @ delta)
        P = pbase[keep] - 2*C3(cc).sum(axis=1) + 4*(bc2[keep] @ (1-delta))
        assert np.all(V >= 0), (Q,tup)
        big = V > 0
        counts["nef"] += mult*len(keep)
        counts["big"] += mult*int(big.sum())
        counts["big_negative"] += mult*int(np.sum(big & (P < 0)))
        counts["big_equality"] += mult*int(np.sum(big & (P == 0)))
        counts["nonbig_negative"] += mult*int(np.sum(~big & (P < 0)))

        def witness(h):
            u = keep[h]
            return (int(a[u]), tuple(map(int,b[u])), tup, int(V[h]), int(P[h]))

        if big.any():
            good = np.flatnonzero(big)
            h = good[P[good].argmin()]
            obj = witness(h)
            if best is None or obj[-1] < best[-1]:
                best = obj
                if obj[-1] < 0:
                    hit = (obj, tuple(map(str,z)))
            eq = np.flatnonzero(big & (P == 0))
            if len(eq):
                obj = witness(eq[V[eq].argmax()])
                if eqmax is None or obj[-2] > eqmax[-2]:
                    eqmax = obj
            for A in np.unique(a[keep[good]]):
                hset = good[a[keep[good]] == A]
                score = int(P[hset].min())
                global_by_a[int(A)] = min(global_by_a.get(int(A),score),score)
    print("Q", Q, dict(counts), "minimizer(a,b,t,V,P)", best,
          "largest V at equality", eqmax, "negative witness", hit, flush=True)
print("minimum P at each a among all big cases:", sorted(global_by_a.items()))
```
