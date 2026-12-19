```python
from itertools import combinations

seed = (164,305,168,338,329,196,148,38,11)
owner = (0,1,2,3,4,5,6,7,8,0,6,8)
V = set(range(12))
E = {(a,b) for a in V for b in V if a != b and
     (owner[a] == owner[b] or (seed[owner[a]] >> owner[b]) & 1)}
P = {0,2,5,6,7,8}  # out-low; complement is in-low
old = {(u,v) for u in range(9) for v in range(9) if (seed[u] >> v) & 1}
e = (1,5)

# Check all separator sizes directly. For each cut, M is the largest
# allowed lift on which e could be the sole crossing.
for size in range(3):
    tested = degree_ok = quotient_ok = both = 0
    for sep in combinations(sorted(V - set(e)), size):
        S = set(sep)
        movable = sorted(V - S - set(e))
        for bits in range(1 << len(movable)):
            L = {1} | {v for i,v in enumerate(movable) if bits >> i & 1}
            R = V - L - S
            M = {(a,b) for a,b in E if a not in L or b not in R or (a,b) == e}
            outd, ind = [0]*12, [0]*12
            for a,b in M:
                outd[a] += 1
                ind[b] += 1
            d = all(outd[v] >= 3 + (v not in P) and ind[v] >= 3 + (v in P)
                    for v in V)
            missing = old - {(owner[a],owner[b]) for a,b in M}
            tested += 1
            degree_ok += d
            quotient_ok += not missing
            both += d and not missing
            if d:
                print("degree-surviving cut: S =", sep, "L =", sorted(L),
                      "R =", sorted(R), "missing seed arcs =", sorted(missing))
    print("|S|, tested, degree lower bounds pass, quotient passes, both:",
          size, tested, degree_ok, quotient_ok, both)
```
