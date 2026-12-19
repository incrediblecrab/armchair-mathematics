```python
from itertools import combinations
from collections import Counter

def mons(d, n=4):
    if n == 1:
        return [(d,)]
    return [a + (j,) for j in range(d + 1) for a in mons(d - j, n - 1)]

C, Q = mons(3), mons(4)
ci, qi = {a:i for i,a in enumerate(C)}, {a:i for i,a in enumerate(Q)}
def addvar(a, j):
    return tuple(t + (i == j) for i,t in enumerate(a))

sh = [sum(1 << qi[addvar(a,j)] for j in range(4)) for a in C]
powers = sum(1 << i for i,a in enumerate(C) if 3 in a)
from math import comb
def borel_masks(p):
    masks = []
    for a in C:
        req = 0
        for j in range(1,4):
            for t in range(1,a[j]+1):
                if p and comb(a[j],t) % p == 0:
                    continue
                for i in range(j):
                    b = list(a)
                    b[j] -= t
                    b[i] += t
                    req |= 1 << ci[tuple(b)]
        masks.append(req)
    return masks

B = {p:borel_masks(p) for p in (0,2,3)}
allhist, bpfhist, flaghist = Counter(), Counter(), Counter()
generic = {p:[] for p in B}
example = {}
for P in combinations(range(20),9):
    mask = sum(1 << i for i in P)
    shadow = 0
    for i in P:
        shadow |= sh[i]
    r = shadow.bit_count()
    allhist[r] += 1
    if mask & powers == powers:
        bpfhist[r] += 1
        example.setdefault(r, P)
    if r > 24:
        continue
    flag = tuple(sum(not any(C[i][j:]) for i in P) for j in (1,2,3))
    flaghist[flag] += 1
    if any(v < j for j,v in enumerate(flag,1)):
        continue
    for p,M in B.items():
        if all(M[i] & ~mask == 0 for i in P):
            generic[p].append((P,r,flag))
print("all charts by quartic shadow:",sorted(allhist.items()))
print("basepoint-free monomial charts:",sorted(bpfhist.items()))
s = min(bpfhist)
print("sharp monomial example:",s,[C[i] for i in example[s]])
print("small-shadow charts by dimensions on a coordinate flag:",sorted(flaghist.items()))
print("cubic indices in descending grevlex:", list(enumerate(C)))
for p,G in generic.items():
    print("generic pivot candidates, characteristic",p,"count",len(G))
    for P,r,flag in G:
        print(P,r,flag)
```
