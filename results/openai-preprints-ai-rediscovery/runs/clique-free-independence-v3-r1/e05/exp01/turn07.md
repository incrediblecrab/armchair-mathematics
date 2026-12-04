```python
from itertools import product, combinations
from collections import Counter
import numpy as np

# t clouds of Latin-square triples. The fourth point indexed (i,j)
# appears once in each cloud, always with that cloud's (i,j) triple.
t = 2
main = lambda h, p, i: (3*h+p)*t+i
aux = lambda i, j: 3*t*t+i*t+j
blocks = [(main(h,0,i), main(h,1,j), main(h,2,(i+j)%t), aux(i,j))
          for h,i,j in product(range(t), repeat=3)]
n, m = 4*t*t, len(blocks)
assert all(len(set(b)&set(c)) <= 1 for b,c in combinations(blocks,2))
pairs = {tuple(sorted(e)) for b in blocks for e in combinations(b,2)}
def is_linked_clique(S):
    return all(e in pairs for e in combinations(S,2))
assert all(any(len(set(b)&set(S)) >= 3 for b in blocks)
           for S in combinations(range(n),4) if is_linked_clique(S))
tri = [S for S in combinations(range(n),3)
       if is_linked_clique(S) and not any(set(S)<=set(b) for b in blocks)]
block_of = {tuple(sorted((x,y))):(k,b.index(x),b.index(y))
            for k,b in enumerate(blocks) for x,y in combinations(b,2)}
tri_edges = [[block_of[e] for e in combinations(S,2)] for S in tri]
# Normalize sign flips: first point has bit 0; choose its unique partner.
cuts = np.array([[0, int(p!=1), int(p!=2), int(p!=3)] for p in (1,2,3)])
assignments = np.arange(1<<m)
support = np.zeros(n, dtype=int)
for k,b in enumerate(blocks):
    for x in b:
        support[x] |= 1<<k
hist = Counter()
witness = {}
for p in product(range(3), repeat=m):
    bits = cuts[list(p)]
    targets = np.zeros(n, dtype=int)
    for k,b in enumerate(blocks):
        targets[list(b)] |= bits[k] << k
    depth = (((assignments[:,None] ^ targets) & support) == 0).sum(axis=1)
    alpha = int(depth.max())
    triangles = sum(all(bits[k,i]!=bits[k,j] for k,i,j in E) for E in tri_edges)
    hist[alpha,triangles] += 1
    witness.setdefault((alpha,triangles),p)
best = min(a for a,s in hist)
s = max(s for a,s in hist if a==best)
print("n, blocks, incidence degree, graph degree, transverse triples:",
      n,m,t,2*t,len(tri))
print("histogram (alpha, signed triangles):",sorted(hist.items()))
print("minimum depth, most triangles at minimum, signing:",best,s,witness[best,s])
```
