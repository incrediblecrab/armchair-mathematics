```python
from itertools import product, permutations
from collections import Counter
import numpy as np

# Every matching edge is directed from + to -. Its state records both endpoint
# colours in that order. A row transfer is indexed by (h-edge, d-edge).
edges = list(permutations(range(4), 2))
states = list(product(edges, repeat=2))
# In port order (h-,h+,d-,d+), specify the opposite of each port.
opposites = [(1,0,3,2), (2,3,0,1), (3,2,1,0)]
T = []
for opp in opposites:
    M = np.zeros((144,144), dtype=np.uint8)
    for i, (hi,di) in enumerate(states):
        for k, (ho,do) in enumerate(states):
            own = (hi[1],ho[0],di[1],do[0])
            mate = (hi[0],ho[1],di[0],do[1])
            for p in range(4):
                neighbours = {own[q] for q in range(4) if q not in (p,opp[p])}
                neighbours.add(mate[p])
                if own[p] in neighbours or len(neighbours) != 2:
                    break
            else:
                M[i,k] = 1
    T.append(M)

def compose(A,B):
    # The factors are 0/1 and every dot product has only 144 terms.
    return (A @ B != 0).astype(np.uint8)

A, B = {}, {}
for u,v in product(range(3), repeat=2):
    seg = compose(T[u],T[v])
    # Rows 1,2: (X,L0,Y,R2) -> matrix indexed by (L0,R2) and (X,Y).
    A[u,v] = seg.reshape((12,)*4).transpose(1,3,0,2).reshape(144,144).copy()
    for w in range(3):
        longseg = compose(seg,T[w])
        # Rows 3,4,0: (Y,L2,X,R0) -> (X,Y) and (L2,R0).
        B[u,v,w] = longseg.reshape((12,)*4).transpose(2,0,1,3).reshape(144,144).copy()

relations = {}
unique = {}
diag_hist = Counter()
for word in product(range(3), repeat=5):
    u,v,w,x,y = word
    joined = compose(A[v,w],B[x,y,u])
    # (L0,R2,L2,R0) -> (L0,L2,R0,R2).
    C = joined.reshape((12,)*4).transpose(0,2,3,1).reshape(144,144).copy()
    relations[word] = C
    unique.setdefault(C.tobytes(),word)
    diag_hist[int(C.trace())] += 1

common = np.minimum.reduce([relations[w] for w in unique.values()])
print("row relation sizes:", [int(t.sum()) for t in T])
print("columns, distinct relations:",len(relations),len(unique))
print("one-column diagonal size -> number of columns:",sorted(diag_hist.items()))
print("intersection size:",int(common.sum()))
print("common looping states with first edge normalized to (0,1):",
      [s for i,s in enumerate(states) if common[i,i] and s[0]==(0,1)])
power = common
counts = []
for n in range(1,8):
    counts.append(int(power.trace()))
    power = compose(power,common)
print("diagonal sizes of intersection powers, lengths 1..7:",counts)
print("sparsest column (entries, row types 0..4):",
      min((int(C.sum()),w) for w,C in relations.items()))
```
