```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, isqrt
import numpy as np
import networkx as nx

# Uniform Gray-chord rejection: let M be the number of marks incident
# to a chord. There is a spanning tree with >= M/4 leaves, independently
# of subdivisions. To see it, cut the marked cycle into a forward path.
# For each v with a chord uv from an earlier u, consider switching
# the parent of v from v-1 to u. The arcs (v-1)->u form a forest
# (outdegree <= 1, strictly decreasing). Pick the bipartition side
# containing more tails. Switching just these tails makes each a leaf:
# it loses its only path child and no switch attaches a child to it.
# Either path orientation can be used; their candidate counts sum to
# at least M. Extend the tree across subdivisions as in turns 1-2.
#
# For degrees <= 8 put a=1/sqrt(8), z=1/sqrt(2), x=1/sqrt(d).
# On a chord (x-y)^2 <= (x-a)^2+(y-a)^2. Maximizing over subdivisions
# makes all rim gaps long. Thus S charges each marked vertex at most
# 2(z-x)^2 + (d-2)(x-a)^2, and marks without chords cost zero.
Q = 10**15
def sqhi(d,e):
    return F(1,d)+F(1,e)-F(2*isqrt(Q*Q//(d*e)),Q)

for d in range(3,9):
    u = (2*sqhi(2,d)+(d-2)*sqhi(d,8)) if d != 8 else F(1,4)
    # When d=8, x=a=z/2, so the charge is exactly 1/4.
    assert u <= F(1,4)
    print("degree",d,"per-mark charge <=",u)
print("All Gray chord subsets with maximum degree <=8: S <= M/4 <= k.")

# This includes every dimension at rim span <=127. For flipped Gray
# bit b, the partner is the mirror around an odd multiple of 2^b in
# half-integer coordinates i+1/2. Circular wrap also permits center 0
# (or N) for the top bit. For b>=7 these distinct possible centers
# are spaced >=128 apart. A span <=127 allows at most one such bit,
# besides the seven low bits. Check the cap directly at finite sizes.
for dim in range(3,15):
    N = 1<<dim
    mx = max(sum(min(s,N-s)<=127 for b in range(dim)
                 for s in [abs(i-(i^((1<<(b+1))-1)))]) for i in range(N))
    assert mx <= 8
    print("span 127, dimension",dim,"max possible degree",mx)

# Directly maximize the radius at fixed order and unit-gap pattern
# for the smallest-margin sampled Gray leaf certificate from turn 1.
# Marks 0,...,63 cyclic; chord 2j -- (2j+3) mod 64; all gaps >=2.
N = 64
A = np.array(list(range(N))+list(range(0,N,2)), dtype=np.int32)
B = np.array([(i+1)%N for i in range(N)]+[(i+3)%N for i in range(0,N,2)],
             dtype=np.int32)
def radius(tokens, crosscheck=False):
    lengths = np.r_[np.full(N,2),np.ones(N//2,dtype=int)].astype(np.int32)
    for i in tokens:
        lengths[i] += 1
    D = np.full((N,N),10**6,dtype=np.int32)
    np.fill_diagonal(D,0)
    D[A,B] = D[B,A] = lengths
    for j in range(N):
        D = np.minimum(D,D[:,j,None]+D[j,None,:])
    seg = np.repeat(np.arange(N), lengths[:N]-1)
    t = np.concatenate([np.arange(1,h,dtype=np.int32) for h in lengths[:N]])
    P = np.vstack((D,np.minimum(D[A[seg]]+t[:,None],
                                D[B[seg]]+(lengths[seg]-t)[:,None])))
    far = (P[:,A]+P[:,B]+lengths)//2
    rows = N+np.arange(len(seg))
    far[rows,seg] = np.maximum((t+P[rows,A[seg]])//2,
                               (lengths[seg]-t+P[rows,B[seg]])//2)
    ecc = far.max(axis=1)
    if crosscheck:
        G = nx.Graph()
        new = N
        for a,b,h in zip(A,B,lengths):
            nx.add_path(G,[int(a),*range(new,new+h-1),int(b)])
            new += h-1
        assert list(ecc) == [nx.eccentricity(G,i) for i in range(new)]
    return int(ecc.min())

def canonical(t):
    return min(tuple(sorted((v-2*(u//2))%N for v in t)) for u in t) if t else ()

for excess in range(4):
    hist = Counter()
    witnesses = {}
    seen = set()
    for t in combinations_with_replacement(range(N),excess):
        if t and t[0]>=2:
            break
        c = canonical(t)
        if c in seen:
            continue
        seen.add(c)
        r = radius(c, crosscheck=len(seen)==1)
        orbit = len({tuple(sorted((v+s)%N for v in c)) for s in range(0,N,2)})
        hist[r] += orbit
        witnesses.setdefault(r,c)
    assert sum(hist.values()) == comb(N+excess-1,excess)
    print("order",128+excess,"R = 128/sqrt(6) + 32/3 +",F(excess,2),
          "radius histogram",dict(sorted(hist.items())),
          "maximum attained with extra unit tokens at gaps",witnesses[max(hist)])
```
