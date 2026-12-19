```python
from itertools import product, combinations
from functools import lru_cache
from math import isqrt
from collections import Counter

V = range(4)
E = list(combinations(V, 2))
P = ((0,0,0), (0,0,1), (0,1,0), (0,1,1), (0,1,2))
inc = [[e for e, pair in enumerate(E) if v in pair] for v in V]

# S = n - 2R = sum_edges (1/sqrt(d_u) - 1/sqrt(d_v))^2.
# All bounds below are integers in units of 1/Q^2.
Q = 10**8
T = Q*Q
A = {d: isqrt(T//d) for d in range(1,9)}
B = {d: a + (a*a*d != T) for d,a in A.items()}

@lru_cache(None)
def upper(p,q):
    if p == q:
        return 0
    p,q = sorted((p,q))
    return (B[p]-A[q])**2

@lru_cache(None)
def junction(part, mult):
    blocks = range(max(part)+1)
    # Position j labels the port opposite corridor j. That corridor
    # attaches to the two other ports, deduplicated after contraction.
    ends = [tuple(sorted({part[k] for k in range(3) if k != j}))
            for j in range(3)]
    deg = [len(blocks)-1 + sum(m for m,end in zip(mult,ends) if b in end)
           for b in blocks]
    tri = sum(upper(deg[a],deg[b]) for a,b in combinations(blocks,2))
    return tri, max(deg), tuple(tuple(sorted(deg[b] for b in end)) for end in ends)

@lru_cache(None)
def corridor(left,right):
    a,b = len(left),len(right)
    def attach(ds,k):
        return sum(upper(d,k) for d in ds)
    zero = attach(left,a+b) + attach(right,a+b)
    att = attach(left,a+1) + attach(right,b+1)
    one = att + upper(a+1,b+1)
    long = att + upper(a+1,2) + upper(2,b+1)
    vals = (zero,one,long)  # all L >= 2 have identical S
    return max(vals), vals.index(max(vals))

indices = [(inc[u].index(e),inc[v].index(e)) for e,(u,v) in enumerate(E)]
counts = Counter()
best = {}
def record(key, value, data):
    if key not in best or value > best[key][0]:
        best[key] = (value,data)

for mult in product((1,2), repeat=6):
    local = [{p:junction(p,tuple(mult[e] for e in inc[v])) for p in P} for v in V]
    for parts in product(P,repeat=4):
        if all(p == P[-1] for p in parts):
            continue
        js = [local[v][parts[v]] for v in V]
        s = sum(j[0] for j in js)
        delta_port = max(j[1] for j in js)
        lens = []
        for e,(u,v) in enumerate(E):
            i,j = indices[e]
            val,L = corridor(js[u][2][i],js[v][2][j])
            s += mult[e]*val
            lens.append(L)
        kind = "all_collapsed" if all(p == P[0] for p in parts) else "partial"
        counts[kind,"profiles"] += 1
        counts[kind,"potential_S_gt_2"] += (s > 2*T)
        counts[kind,"not_excluded_by_leaves"] += (s > delta_port*T)
        data = (parts,mult,tuple(lens),delta_port)
        record((kind,"S_upper"),s,data)
        record((kind,"S_minus_port_degree_upper"),s-delta_port*T,data)

print("Degree-defect upper bounds use denominator",T)
print("Pair order",E)
for k,v in sorted(counts.items()):
    print(k,v)
for k,(v,w) in sorted(best.items()):
    print(k,v,"/",T,"witness (partitions, multiplicities, length classes, max port degree)",w)
```

