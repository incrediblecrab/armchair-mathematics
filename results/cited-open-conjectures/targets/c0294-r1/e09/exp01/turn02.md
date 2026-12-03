```python
from itertools import combinations
from collections import Counter
from functools import lru_cache

# Necessary obstruction: for either in-neighbor a of v, G-{v,a} cannot
# have a Hamilton cycle. Such a cycle has 13 edges; at least d^-(a)
# tails beat a and 10 heads are beaten by v. A common edge inserts a,v.
W = (0, 1, 4, 11)
xs = range(-3, 4)
assert all(11 + abs(-4-x) > 14 for x in (3,))  # hence d^-(a) >= 4
v, a = 0, 3
V = set(range(15))
cl = lambda x: x//3
edges = [(i,j) for i in V for j in V if i<j and cl(i)!=cl(j)]

# By the 3-strong Hamiltonicity criterion in the research log, non-Hamiltonicity
# of G-{v,a} requires a cut after removing two further vertices. One of its
# end strong components has size <=5; its size cannot be 2.
def cuttypes(b):
    H = sorted(V-{v,a})
    seen = set()
    for z in combinations(H, 2):
        Z = set(z)
        R = sorted(set(H)-Z)
        for t in (1,3,4,5):
            for side in combinations(R,t):
                S = set(side)
                T = set(R)-S
                if t>1 and any(all(cl(i)==cl(j) for j in S-{i}) for i in S):
                    continue
                groups = [[] for _ in range(5)]
                for i in V:
                    tag = 1 if i==v else 2 if i==a else 3 if i==b else 0
                    role = 0 if i in S else 1 if i in T else 2 if i in Z else 3
                    groups[cl(i)].append((tag,role))
                key = tuple(sorted(tuple(sorted(g)) for g in groups))
                if key not in seen:
                    seen.add(key)
                    yield S,T,Z

@lru_cache(None)
def score_options(bounds, sumlo, sumhi):
    tab = {0:0}
    for lo,hi in bounds:
        nxt = {}
        for old,c in tab.items():
            for x in range(max(-3,lo), min(2,hi)+1):
                k = c + W[abs(x)]
                if k<=14 and k<nxt.get(old+x,15):
                    nxt[old+x] = k
        tab = nxt
    return {s:c for s,c in tab.items() if sumlo<=s<=sumhi}

def feasible(S,T,Z,b):
    # S -> T. Derive individual intervals and the stronger group-total
    # intervals by counting internal edges exactly once, not independently.
    forced = {}
    for i,j in edges:
        if i==0:
            forced[i,j] = j if j in (a,b) else i
        elif i in S and j in T:
            forced[i,j] = i
        elif j in S and i in T:
            forced[i,j] = j
    low,high = [0]*15,[0]*15
    for i,j in edges:
        if (i,j) in forced:
            u = forced[i,j]
            low[u] += 1
            high[u] += 1
        else:
            high[i] += 1
            high[j] += 1
    ds = []
    for A in (S,T,Z|{a}):
        base = -6*len(A)
        free = 0
        for i,j in edges:
            if i in A and j in A:
                base += 1
            elif (i in A) != (j in A):
                if (i,j) in forced:
                    base += forced[i,j] in A
                else:
                    free += 1
        opts = score_options(tuple(sorted((low[i]-6,high[i]-6) for i in A)),
                             base,base+free)
        if not opts:
            return False
        ds.append(opts)
    return any(c+d+ds[2].get(-4-x-y,15)<=14
               for x,c in ds[0].items() for y,d in ds[1].items())

for b in (4,6):
    total,live = Counter(), Counter()
    for S,T,Z in cuttypes(b):
        for direction in ('source','sink'):
            key = len(S),direction
            total[key] += 1
            if feasible(S,T,Z,b) if direction=='source' else feasible(T,S,Z,b):
                live[key] += 1
    print("in-neighbors", (a,b), "cut types (size,direction,total,surviving):",
          [(t,d,total[t,d],live[t,d]) for t,d in sorted(total)], flush=True)
```
