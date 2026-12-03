```python
from itertools import product
from collections import Counter, defaultdict
from math import comb

# Oddness lets us store only the singleton-bit slice z=0. Its odd Fourier
# levels lift unchanged, and its even levels acquire one singleton bit.
# Thus the full table is quintic iff this (3,4,4) slice has degree <= 5.
# First enumerate every admissible (4,4) layer at fixed first-block weight.
D = [[(-1)**(k-i)*comb(k,i) for i in range(k+1)] for k in range(5)]
def diff(v,k):
    return sum(t*x for t,x in zip(D[k],v))
rows = defaultdict(list)
for r in product(range(2),repeat=5):
    rows[diff(r,4)].append((r,tuple(diff(r,q) for q in range(5))))
def layers():
    for t,h in product(rows,range(-4,5)):
        # D_y^4 must be affine in x; endpoints lie in [-8,8].
        choices = [rows.get(t+i*h,()) for i in range(5)]
        for rr in product(*choices):
            c = {(p,q):diff([v[1][q] for v in rr],p)
                 for q in range(5) for p in range(5) if p+q>=3}
            if any(w for (p,q),w in c.items() if p+q>5):
                continue
            key = tuple(tuple(w for (p,q),w in sorted(c.items()) if p+q==k)
                        for k in (5,4,3))
            yield key, tuple(v[0] for v in rr)
G=defaultdict(Counter)
for (k5,k4,k3),r in layers():
    G[k5][k4,k3]+=1
print("layers",sum(sum(g.values()) for g in G.values()),"degree-5 buckets",len(G))
print("largest buckets (tables, distinct k4, distinct k4/k3)",
      sorted([(sum(g.values()),len({a for a,b in g}),len(g)) for g in G.values()],reverse=True)[:12])
print("max multiplicity at fixed k5,k4,k3",max(max(g.values()) for g in G.values()))
```
