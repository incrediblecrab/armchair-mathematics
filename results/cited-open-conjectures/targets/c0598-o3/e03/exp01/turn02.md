```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
import numpy as np

M = [(0,3),(1,4),(2,5)]
V = [p for p in combinations(range(6),2) if p not in M]
K = [sum(1 << j for j,q in enumerate(V) if set(p).isdisjoint(q)) for p in V]
stars = [sum(1 << j for j,p in enumerate(V) if i in p) for i in range(6)]
U = (1 << 12)-1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def build(labels, same_type_clique=True):
    A = K[:] + [0]*(1+len(labels))
    def edge(i,j):
        A[i] |= 1 << j
        A[j] |= 1 << i
    for b,i in enumerate(labels,13):
        edge(12,b)
        for j in bits(stars[i]):
            edge(b,j)
        for d in range(13,b):
            if labels[d-13] != i or same_type_clique:
                edge(b,d)
    return A

def paths(A, region, n):
    def rec(last, avail, left):
        if left == 0:
            yield 1
        else:
            for j in bits(A[last] & avail):
                yield from rec(j, avail & ~A[last] & ~(1 << j), left-1)
    for i in bits(region):
        yield from rec(i,region ^ (1 << i),n-1)

def connected(A,R):
    seen = 0
    front = R & -R
    while front:
        seen |= front
        new = 0
        for i in bits(front):
            new |= A[i]
        front = new & R & ~seen
    return bool(R) and seen == R

def game(A,R,c):
    n = len(A)
    N = [a | (1 << i) for i,a in enumerate(A)]
    moves = [list(bits(m)) for m in N]
    E = np.full((n,)*c,R,dtype=np.int64)
    for axis in range(c):
        shape = [1]*c
        shape[axis] = n
        E &= ~np.array(N,dtype=np.int64).reshape(shape)
    ix = tuple(zip(*combinations_with_replacement(range(n),c)))
    hist = []
    while True:
        hist.append(sum(int(m).bit_count() for m in E[ix]))
        D = np.zeros_like(E)
        for r in bits(R):
            D |= ((E & N[r]) != 0).astype(np.int64) << r
        for axis in range(c):
            W = np.moveaxis(D,axis,0)
            D = np.moveaxis(np.stack([np.bitwise_and.reduce(W[js],axis=0)
                                      for js in moves]),0,axis)
        F = E & D
        if np.array_equal(F,E):
            return bool(np.all(E)), hist, min(int(m).bit_count() for m in E[ix])
        E = F

# The only two-bank freedom between distinct surviving types was ruled out
# in turn 1. Within one type a nonedge separates its other endpoint from
# K minus the star when the first endpoint's closed neighborhood is deleted.
bad_pair_checks = 0
for i in range(6):
    A = build([i,i],False)
    R = ((1 << len(A))-1) & ~(A[13] | (1 << 13))
    assert R & U == U ^ stars[i] and not connected(A,R)
    bad_pair_checks += 1
print("same-type nonedge separation checks:",bad_pair_checks)

# Therefore only clique blowups can pass the required connectivity test.
# Reduce true-twin cliques to representatives. The 48 label symmetries
# permute the missing pairs and can flip each pair independently.
orbits = defaultdict(list)
for mask in range(1,64):
    s = tuple(bits(mask))
    key = tuple(sorted(sum(i in s for i in p) for p in M))
    orbits[key].append(s)

def dominating_opening(labels,i):
    a,b = next(p for p in M if i not in p)
    return (13+labels.index(i),
            V.index(tuple(sorted((i,a)))), V.index(tuple(sorted((i,b)))))

def uncovered(A,C):
    Z = (1 << len(A))-1
    for j in C:
        Z &= ~(A[j] | (1 << j))
    return Z

# This model has all six types and a same-type nonneighbor for every bank
# vertex. Domination checks here cover arbitrary multiplicities: every
# outside bank vertex has either the opening's type or a different type.
labels = [0,1,2,3,4,5]*2
A = build(labels,False)
for i in range(6):
    C = dominating_opening(labels,i)
    print("bank type, K cop labels, undominated vertices in universal test:",
          i,V[C[1]],V[C[2]],list(bits(uncovered(A,C))))
    assert not uncovered(A,C)

print("classes: labels | orbit size | P6 | geometry passes (K,root,bank) |"
      " stationary evasion passes (K,root,bank) | root min starts |"
      " unrestricted 2-cop evasion | unrestricted 3-cop state counts")
totals = Counter()
for key, members in sorted(orbits.items()):
    s = min(members)
    A = build(s)
    full = (1 << len(A))-1
    p6 = sum(paths(A,full,6))//2
    assert p6 == 0
    geom, stat = [0]*3, [0]*3
    rootmin = None
    for u,a in enumerate(A):
        R = full & ~(a | (1 << u))
        if not connected(A,R) or not next(paths(A,R,5),0):
            continue
        j = 0 if u < 12 else (1 if u == 12 else 2)
        geom[j] += 1
        evades,_,minimum = game(A,R,2)
        stat[j] += evades
        if u == 12:
            rootmin = minimum
    ev2,_,_ = game(A,full,2)
    ev3,h3,_ = game(A,full,3)
    print(s,len(members),p6,geom,stat,rootmin,ev2,h3)
    assert not ev3
    for i in s:
        assert not uncovered(A,dominating_opening(s,i))
    totals['subsets'] += len(members)
    totals['all_geometry'] += (sum(geom) == len(A))*len(members)
    totals['all_stationary'] += (sum(stat) == len(A))*len(members)
    totals['two_cops_lose'] += ev2*len(members)
print("subset-weighted totals:",dict(totals))
```
