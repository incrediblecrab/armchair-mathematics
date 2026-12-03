```python
from itertools import combinations, permutations, product
from collections import Counter

pairs = tuple(combinations(range(5), 2))
perms = tuple(permutations(range(5)))

def relabel(A, p):
    R = [0]*5
    for i, mask in enumerate(A):
        R[p[i]] = sum(1 << p[j] for j in range(5) if mask >> j & 1)
    return tuple(R)

reps, witness = [], {}
for c in product(range(3), repeat=len(pairs)):
    A = [0]*5
    for (i,j), d in zip(pairs,c):
        if d == 1: A[i] |= 1 << j
        if d == 2: A[j] |= 1 << i
    A = tuple(A)
    if 0 not in A:
        if A not in witness:
            reps.append(A)
            for p in perms:
                witness.setdefault(relabel(A,p), (A,p))
        assert relabel(*witness[A]) == A
assert (len(reps),len(witness)) == (152,16168)

# X_i = B-successors of i, y_i = |X_i|, D_i = A-successors of i,
# H_i = D_i union their A-successors. Let q be the number of vertices
# in (union_{k in D_i} X_k) \ X_i. For an arc i->b with b in X_i,
# second targets comprise at least H_i\D_i, these q B targets, all
# b's A-targets outside H_i, and all b's targets outside A union B.
# Those four sets are disjoint. Badness at i and degree >=5 at b
# therefore give
#   |N(b) intersect (H_i union B)| >= |H_i|-|D_i|+q+6-deg(i).
# Summing over b: in B we have at most choose(y_i,2)+y_i*(m-y_i).
# A target k in H_i admits at most min(y_i,m-y_k) incoming arcs
# from X_i. If k in D_i, at most q of X_k are outside X_i, so the
# capacity tightens to min(y_i,m-y_k,y_i+q-y_k).
# This last bound tests even the cyclic tournament case without inspecting
# the identities of the missing B neighbors.

for m in range(5):
    totals = Counter()
    for A in reps:
        D = [set(j for j in range(5) if row >> j & 1) for row in A]
        H = [ds.union(*(D[k] for k in ds)) for ds in D]
        for Y in product(*(range(5-len(ds), m+1) for ds in D)):
            totals['profiles'] += 1
            def admissible(i, q):
                y = Y[i]
                s, h = len(D[i]), len(H[i])
                if any(Y[k] > y+q for k in D[i]):
                    return False
                base = h-s+q
                need = base + 6 - (s+y)
                cap = y*(y-1)//2 + y*(m-y)
                cap += sum(min(y, m-Y[k], y+q-Y[k]) for k in D[i])
                cap += sum(min(y, m-Y[k]) for k in H[i]-D[i])
                return base < s+y and y*need <= cap
            bad = [i for i in range(5)
                   if not any(admissible(i,q) for q in range(m-Y[i]+1))]
            if not bad:
                raise ArithmeticError(("surviving profile",m,A,Y))
            totals['rejected'] += 1
            totals['labeled_rejected'] += sum(1 for p in perms if relabel(A,p)==A)**-1 * 120 if False else 0
    print(m, "profiles", totals["profiles"], "rejected", totals["rejected"])
```
