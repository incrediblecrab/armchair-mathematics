```python
import numpy as np
from collections import Counter

E = np.eye(8, dtype=np.int64)
C = 2 * E
for i, j in [(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(3,8)]:
    C[i-1,j-1] = C[j-1,i-1] = -1
theta = np.array([2,4,6,5,4,3,2,3])
assert (C @ theta == E[6]).all() and theta @ C @ theta == 2
S = [E - np.outer(E[i], C[i]) for i in range(8)]

# A shortest path to a root gives the minimum of its right stabilizer coset.
roots, reps, words = [theta], [E], [()]
index, parent = {tuple(theta): 0}, [None]
for a, r in enumerate(roots):
    for i, s in enumerate(S):
        u = s @ r
        if tuple(u) not in index:
            index[tuple(u)] = len(roots)
            roots.append(u)
            reps.append(s @ reps[a])
            words.append((i+1,) + words[a])
            parent.append((a, i))
R, A = np.array(roots), np.array(reps)
n = len(R)
length = np.array(list(map(len, words)))
assert n == 240 and length.max() == 57
positive = R[(R >= 0).all(axis=1)]
T = np.array([E - np.outer(r, r @ C) for r in positive])
assert len(T) == 120 and sum(r[6] == 0 for r in positive) == 63
for a in range(n):
    assert np.array_equal(A[a] @ theta, R[a])
    assert ((positive @ A[a].T <= 0).all(axis=1)).sum() == length[a]

# below[b,a] uses all projected subwords of a reduced word for b.
# Prepending s allows either skipping s or acting by s on the subword image.
simple_image = np.array([[index[tuple(s @ r)] for r in R] for s in S])
below = np.zeros((n,n), dtype=bool)
below[0,0] = True
for b in range(1,n):
    c,i = parent[b]
    old = np.flatnonzero(below[c])
    below[b,old] = below[b,simple_image[i,old]] = True

image = np.empty((n,len(T)), dtype=int)
eligible = np.zeros((n,n), dtype=bool)  # [a,p], upward only
for k,t in enumerate(T):
    p = np.array([index[tuple(u)] for u in R @ t.T])
    image[:,k] = p
    exact = (t @ A == A[p]).all(axis=(1,2))
    keep = np.flatnonzero(exact & (length < length[p]))
    eligible[keep,p[keep]] = True
assert ((image == np.arange(n)[:,None]).sum(axis=1) == 63).all()
assert all(len(set(row)) == 58 for row in image)
assert not (eligible & ~below.T).any()

# Independent order check: close the actual length-one reflection edges.
closure = np.eye(n, dtype=bool)
for b in range(n):
    for a in np.flatnonzero(eligible[:,b] & (length == length[b]-1)):
        closure[b] |= closure[a]
assert np.array_equal(closure, below)

degree = below[:, image].sum(axis=2)  # full degree, counting all 120 labels
Q = degree - (63 + length[:,None])
assert (Q[below] >= 0).all() and (Q.diagonal() == 0).all()
b56, = np.flatnonzero(length == 56)
s7 = simple_image[6,0]
assert below[b56].sum() == 239 and eligible[0,s7]
assert tuple(degree[b56,[0,s7]]) == (119,120)
print("Calibration: quotient length, full length, quotient degrees, full degrees, defects, eligible:",
      56, 119, (56,57), tuple(map(int,degree[b56,[0,s7]])),
      tuple(map(int,Q[b56,[0,s7]])), bool(eligible[0,s7]))

stats, neighbor_counts, hits = Counter(), Counter(), []
best = None
for b in range(n):
    pos = below[b] & (Q[b] > 0)
    stats["tops_with_positive_defect"] += int(pos.any())
    for a in np.flatnonzero(below[b]):
        stats["comparable_pairs"] += 1
        if Q[b,a] > 0:
            stats["positive_at_start"] += 1
            continue
        stats["zero_at_start"] += 1
        witnesses = np.flatnonzero(pos & below[:,a])
        if not len(witnesses):
            continue
        stats["zero_with_positive_above"] += 1
        good = np.flatnonzero(pos & eligible[a])
        neighbor_counts[len(good)] += 1
        if any(length[p] == length[a]+1 for p in good):
            stats["detected_by_cover"] += 1
        elif len(good):
            stats["detected_only_by_longer_edge"] += 1
        projected = set(image[a]) & set(witnesses)
        if projected - set(good):
            stats["has_ineligible_positive_projected_neighbor"] += 1
        if not len(good):
            v = min(projected or set(witnesses), key=lambda p: (length[p],p))
            neighbors = np.flatnonzero(eligible[a] & below[b])
            key = (length[b], len(neighbors), length[a], b, a)
            hits.append((a,b))
            if best is None or key < best[0]:
                best = (key,a,b,v,neighbors)

print("Cosets, reflections, upward representative edges:", n, len(T), int(eligible.sum()))
print("Pair counts:", dict(stats))
print("Positive eligible neighbor multiplicities for zero starts with a witness:",
      sorted(neighbor_counts.items()))
print("Counterexample pairs:", len(hits))
if best is not None:
    _,a,b,v,neighbors = best
    def describe(p):
        return ("".join(map(str,words[p])) or "e", R[p].tolist(),
                int(length[p]), int(degree[b,p]), int(Q[b,p]))
    print("Certificate rows: word (left to right), root, minimum length, full degree, defect")
    for name,p in [('a',a),('b',b),('v',v)]:
        print(name, describe(p))
    print("All eligible upward neighbors below b:", [describe(p) for p in neighbors])
    print("Positive witness is reached in projection by reflection root(s):",
          positive[image[a] == v].tolist())
```
