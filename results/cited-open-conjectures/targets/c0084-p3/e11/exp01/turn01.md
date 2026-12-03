```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Coordinates are doubled, for both roots and weights. Paper numbering:
# 1--2--3--4--5--6--7, with 8 attached to 3.
def pair(i, a, j, b):
    v = [0]*8
    v[i], v[j] = a, b
    return tuple(v)

a1 = (1,-1,-1,-1,-1,-1,-1,1)
S = [a1] + [pair(i,-2,i+1,2) for i in range(6)] + [pair(0,2,1,2)]
R = [pair(i,a,j,2) for i,j in combinations(range(8),2) for a in (-2,2)]
R += [s+(1,) for s in product((-1,1), repeat=7) if s.count(-1)%2 == 0]
positive = set(R)
assert len(positive) == 120 and set(S) <= positive

def reflect(v,r):
    n = sum(x*y for x,y in zip(v,r))
    assert n%4 == 0
    return tuple(x-(n//4)*y for x,y in zip(v,r))

origin = (0,0,0,0,0,0,0,4)
points, index = [origin], {origin:0}
parent, letter, rank = [-1], [-1], [0]
for k,v in enumerate(points):
    for j,r in enumerate(S):
        u = reflect(v,r)
        if u not in index:
            index[u] = len(points)
            points.append(u)
            parent.append(k)
            letter.append(j)
            rank.append(rank[k]+1)

N = len(points)
assert N == 2160 and max(rank) == 78
rank = np.array(rank, dtype=np.int16)
T = np.array([[index[reflect(v,r)] for r in R] for v in points], dtype=np.int16)
simple = T[:,[R.index(r) for r in S]]
assert np.all((T == np.arange(N)[:,None]).sum(axis=1) == 42)

# tw_J is maximal iff t sends every J-simple root to a positive root.
labels = [j for j,r in enumerate(R) if all(reflect(a,r) in positive for a in S[1:])]
labels.sort(key=lambda j: rank[T[0,j]])
det = [int(T[0,j]) for j in labels]
print("eligible labels: (2*root, 2*endpoint weight, reflection length)")
for j,k in zip(labels,det):
    length = sum(reflect(a,R[j]) not in positive for a in R)
    assert length == rank[k]
    print(R[j], points[k], length)
assert [R[j] for j in labels] == [a1, pair(6,-2,7,2)]

def word(k):
    out = []
    while k:
        out.append(letter[k]+1)
        k = parent[k]
    return ''.join(map(str,out)) or 'e'

A = np.zeros((N,N), dtype=bool)
A[0,0] = True
for h in range(1,N):
    old = A[parent[h]]
    A[h] = old | old[simple[:,letter[h]]]
    # Independent order check using all rank-one descending reflection edges.
    lower = np.unique(T[h,rank[T[h]] == rank[h]-1])
    check = np.any(A[lower],axis=0)
    check[h] = True
    assert np.array_equal(check,A[h])

def subword_positions(h,z):
    pos, out = 1, []
    while h:
        p = parent[h]
        if not A[p,z]:
            out.append(pos)
            z = int(simple[z,letter[h]])
        pos += 1
        h = p
    assert z == 0
    return out

summary = Counter()
patterns = Counter()
examples = {}
for h,mask in enumerate(A):
    rows = np.flatnonzero(mask)
    L = 42 + int(rank[h])
    d = np.full(N,-1,dtype=np.int16)
    d[rows] = mask[T[rows]].sum(axis=1)
    assert d[rows].min() == d[h] == L
    hist = np.bincount(rank[rows])
    bad = rows[d[rows] > L]
    assert bool(len(bad)) == (not np.array_equal(hist,hist[::-1]))
    region = 'rank<33' if rank[h] < 33 else 'rank>=33'
    if d[0] > L:
        status = 'positive floor'
    elif not len(bad):
        status = 'regular'
    else:
        status = 'decisive zero floor'
        state = tuple('absent' if d[k] < 0 else 'zero' if d[k] == L else 'positive' for k in det)
        patterns[region,state] += 1
        if 'positive' not in state:
            summary[region,'FAILURE'] += 1
        if (region,state) not in examples:
            z = int(bad[0])
            positions = subword_positions(h,z)
            assert len(positions) == rank[z]
            def split(k):
                flags = mask[T[k]]
                return (int((T[k] == k).sum()), int(flags[:56].sum()), int(flags[56:].sum()))
            examples[region,state] = dict(
                top_word=word(h), twice_top_weight=points[h], top_length=L,
                cosets=len(rows), floor_degree=int(d[0]),
                detector_degrees=[None if d[k]<0 else int(d[k]) for k in det],
                witness_word=word(z), twice_witness_weight=points[z],
                witness_subword_positions=positions, witness_degree=int(d[z]),
                counts_fixed_integer_half={word(k):split(k) for k in [0,*det,z] if mask[k]},
                rank_polynomial_coefficients=hist.tolist() if 'positive' not in state else None)
    summary[region,status] += 1

print("top counts:", sorted(summary.items()))
print("decisive counts by (s1, long reflection):", sorted(patterns.items()))
for key,ex in examples.items():
    print("first example",key,ex)
```
