```python
from itertools import product, combinations
from collections import Counter
from math import comb
import numpy as np

F = range(3)
H = [a + ((-sum(a)) % 3,) for a in product(F, repeat=5)]
idx = {a: i for i, a in enumerate(H)}
T = np.zeros((3, 3, 16), dtype=np.int64)
for c in product(F, repeat=6):
    for j in range(c.count(0)):
        T[sum(c[:3]) % 3, sum(c[3:]) % 3, sum(c) + 3*j] += 1

word_h = []
for a,b,c,d,e,f in H:
    p = np.convolve(np.convolve(T[a,b], T[c,d]), T[e,f])
    assert not np.any(p[1::3]) and not np.any(p[2::3])
    word_h.append(p[::3])
word_h = np.array(word_h)

def span(B):
    D = {(0,)*6}
    for b in B:
        D = {tuple((x+k*y) % 3 for x,y in zip(a,b))
             for a in D for k in F}
    return D

def bases(k):
    for piv in combinations(range(5), k):
        free = [(i,j) for i,p in enumerate(piv)
                for j in range(p+1, 5) if j not in piv]
        for vals in product(F, repeat=len(free)):
            A = [[0]*5 for _ in piv]
            for i,p in enumerate(piv):
                A[i][p] = 1
            for (i,j),v in zip(free, vals):
                A[i][j] = v
            yield tuple(tuple(r) + ((-sum(r)) % 3,) for r in A)

roots = {}
for i,j in combinations(range(6), 2):
    roots[i,j] = tuple((int(k==i)-int(k==j)) % 3 for k in range(6))

def rank3(rows):
    echelon = {}
    for row in rows:
        a = list(row)
        for j in range(6):
            if a[j]:
                if j not in echelon:
                    echelon[j] = [(x*a[j]) % 3 for x in a]
                    break
                v = a[j]
                a = [(x-v*y) % 3 for x,y in zip(a,echelon[j])]
    return len(echelon)

one = Counter()
for ijk in __import__('itertools').combinations_with_replacement(range(18), 3):
    s = [0]*6
    for i in ijk:
        s[i//3] += 1
    one[tuple(x%3 for x in s)] += 1

def test(B):
    D = span(B)
    h = tuple(map(int, word_h[[idx[a] for a in D]].sum(axis=0)))
    assert h == h[::-1] and h[0] == 1
    assert sum(h) == 6**3 * 3**(9+len(B))
    assert h[1]+16 == 1+sum(one[a] for a in D)
    g = []
    for i in range(8):
        g.append(h[i]-sum(x*comb(15-2*j,i-j) for j,x in enumerate(g)))
    rootrank = rank3(r for r in roots.values() if r in D)
    onerank = rank3(a for a in D if one[a])
    reps = tuple(i for i in range(6)
                 if all(roots[j,i] not in D for j in range(i)))
    assert len(reps) == 6-rootrank
    supported = [a for a in D if all(i in reps or not a[i] for i in range(6))]
    assert len(supported) == 3**(len(B)-rootrank)
    return h,tuple(g),onerank,reps,len(supported)

seed = ((1,0,1,0,1,0),(0,1,1,0,0,1))
print("seed: h, gamma, degree-one code rank, clique reps (zero-based), clique index")
print(test(seed))

stats = Counter()
patterns = Counter()
root_min = {}
profiles = set()
survivors = []
first_neg = {}
for k in range(6):
    for B in bases(k):
        h,g,r,reps,I = test(B)
        neg = tuple(i for i,v in enumerate(g) if v<0)
        stats[k,"total"] += 1
        stats[k,"spans"] += r==k
        stats[k,"clique_pass"] += I==1
        stats[k,"negative"] += bool(neg)
        stats[k,"neg_spans"] += bool(neg) and r==k
        stats[k,"neg_clique_pass"] += bool(neg) and I==1
        profiles.add(g)
        if I==1:
            root_min[k] = tuple(min(x,y) for x,y in zip(root_min.get(k,g),g))
        if neg:
            patterns[neg] += 1
            first_neg.setdefault(k,(B,g,r,I))
            if I==1 and r==k:
                survivors.append((B,g))
print("rank total spans clique_pass negative neg_spans neg_clique_pass")
for k in range(6):
    print(k, *(stats[k,x] for x in ("total","spans","clique_pass","negative",
                                      "neg_spans","neg_clique_pass")))
print("distinct gamma profiles",len(profiles))
print("negative index sets and counts",sorted(patterns.items()))
print("coordinatewise gamma minima among clique-pass codes by rank",root_min)
print("first negative per rank (basis, gamma, degree-one rank, clique index)",first_neg)
print("survivors",len(survivors),survivors[:3])
```
