```python
from math import comb
from bisect import bisect_right
from collections import Counter
from itertools import combinations
from shutil import which
from sympy import primerange

P = list(primerange(2, 8250))
def layers(N, d):
    i = bisect_right(P, N-d)
    return [N-p for p in reversed(P[max(0, i-3):i]) if 2*p > N]

# Check the claimed band coverage against direct integer moments, including
# the positive controls of constant-one profiles on six and seven nodes.
controls = []
tested = Counter()
for N in range(5, 16):
    for m in (6, 7):
        for nodes in combinations(range(N+1), m):
            d = min(nodes[0], N-nodes[-1])
            bands = layers(N, d)
            for cuts in (False, True):
                tested[m, cuts] += 1
                mass = [(-1)**(k + (i if cuts else 0))*comb(N,k)
                        for i,k in enumerate(nodes)]
                if any(sum(a*k**j for k,a in zip(nodes,mass)) for j in range(4)):
                    continue
                counts = [sum(min(k,N-k) <= b for k in nodes) for b in bands]
                assert all(c >= z for c,z in zip(counts,(2,4,5)))
                controls.append((N,m,cuts,nodes,counts))
print("brute force (m,cuts):", dict(tested), "four-zero controls:", controls)

# Estimate the cost of first intersecting the proposed band with the first
# prime's four moment congruences, via two ordered triples plus the anchor.
rows = []
for N in range(8192,8225):
    hist = Counter()
    outer = 0
    for d in range((N-5)//2+1):
        b = next(iter(layers(N,d)), N//2)
        a = min(2*(b-d+1), N-2*d+1)
        hist[a] += 1
        outer += int(d <= b-d)  # anchor can have a partner at the first prime
    rows.append((N, max(hist), sum(c*comb(a-1,3) for a,c in hist.items()), outer))
print("N, max band nodes, anchor-free triples, pairable depths:")
print(*[r for r in rows if r[0] in (8192,8193,8208,8224)],sep="\n")
print("total triples",sum(r[2] for r in rows),"max band",max(r[1] for r in rows))
print("native compiler for the exact inner loop:", [(s,which(s)) for s in ("c++","g++","clang++")])
```
