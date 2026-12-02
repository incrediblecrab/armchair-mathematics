```python
from itertools import product
from collections import defaultdict
from functools import reduce
from operator import and_

def matchings(xs):
    if not xs:
        yield ()
        return
    a = xs[0]
    for j in range(1, len(xs)):
        for rest in matchings(xs[1:j] + xs[j+1:]):
            yield ((a, xs[j]),) + rest

def table(k, matching):
    # Spins in order h[0:k], a[0:k], x[0:8]; a,x together form the petal cycle.
    m = k + 8
    nbr = [[k + (i-1) % m, k + (i+1) % m] for i in range(m)]
    for i in range(k):
        nbr[i].append(i)
    for i, j in matching:
        nbr[k+i].append(2*k+j)
        nbr[k+j].append(2*k+i)
    T = [0] * 16
    for s in product((0, 1), repeat=2*k+8):
        if any(sum(s[u] == s[k+i] for u in ns) > 1 for i, ns in enumerate(nbr)):
            continue
        d = sum(s) - (k+4)  # D/2, counting owned vertices only
        for left, right in product((0, 1), repeat=2):
            h = (left,) + s[:k] + (right,)
            if any((h[i] == h[i+1]) + (h[i+2] == h[i+1]) + (s[k+i] == h[i+1]) > 1
                   for i in range(k)):
                continue
            row = 2*left + s[0]
            col = 2*s[k-1] + right
            T[4*row + col] |= 1 << (d+6)
    return tuple(T)

raw = list(matchings(tuple(range(8))))
valid = [M for M in raw if all(b-a > 1 for a,b in M)]
groups = {}
for k in (1, 2):
    g = defaultdict(list)
    for M in valid:
        g[table(k, M)].append(M)
    groups[k] = g
print("distinct full 4x4 support tables (one-link, two-link, union):",
      len(groups[1]), len(groups[2]), len(set(groups[1]) | set(groups[2])))
print("labeled matchings before/after excluding petal-cycle edges:", len(raw), len(valid))

def subset(A, B):
    return all((a & b) == a for a,b in zip(A,B))

for k, g in groups.items():
    mins = sorted(T for T in g if not any(U != T and subset(U,T) for U in g))
    common = tuple(reduce(and_, col) for col in zip(*g))
    print("links", k, "class sizes", sorted(map(len, g.values())), "minimal tables", len(mins))
    print("intersection masks, row-major, bit d+6 for d=D/2:", common)
    for T in mins:
        print("minimal masks", T, "representative x-pairs (1-based)",
              [(i+1,j+1) for i,j in g[T][0]])
```
