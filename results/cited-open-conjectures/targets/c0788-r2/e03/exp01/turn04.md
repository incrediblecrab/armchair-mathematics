```python
import itertools as it
import math
from collections import Counter, defaultdict
import numpy as np

h = (4,3,3,2,0,0,0,2,3)
heights = [0,1,2,8,3,7]
sizes = [h[y] for y in heights]
T = math.comb(17,9)
ys = [y for y,c in enumerate(h) for _ in range(c)]
counts = Counter(sum(p)%9 for p in it.combinations(ys,9))
P, Q = counts[0], sum(counts[j] for j in (0,3,6))
assert 9*P-2*Q == 5605

occ = np.array([k for k in it.product(*(range(c+1) for c in sizes))
                if sum(k)==9 and sum(a*b for a,b in zip(k,heights))%9==0],
               dtype=np.int16)
types = {}
for c in sorted(set(sizes)):
    groups = defaultdict(list)
    for row in it.combinations(range(9),c):
        sums = [{sum(u)%9 for u in it.combinations(row,k)} for k in range(c+1)]
        signature = tuple((len(z)-1,len({x%3 for x in z})-1) for z in sums)
        groups[signature].append(sum(1<<x for x in row))
    types[c] = sorted(groups.items())
    print("row size",c,"types (ID, increments for k=0..c, number of rows):",
          [(i,s,len(rows)) for i,(s,rows) in enumerate(types[c])])

# Branch on row membership, grouping rows only when all Kneser tests agree.
# A common occupancy with increments >=8 and >=2 works for every completion:
# in the quotient by its stabilizer, the horizontal sumset must be full.
gains = [[np.array(s,dtype=np.int16)[occ[:,j]] for s,_ in types[c]]
         for j,c in enumerate(sizes)]
suffix = [None]*(len(sizes)+1)
suffix[-1] = np.zeros((len(occ),2),dtype=np.int16)
remaining_ways = [1]*(len(sizes)+1)
for j in reversed(range(len(sizes))):
    suffix[j] = suffix[j+1] + np.min(gains[j],axis=0)
    remaining_ways[j] = remaining_ways[j+1]*math.comb(9,sizes[j])

pruned = Counter()
leaves = []
def search(j,g,ids,ways):
    lb = g + suffix[j]
    if np.any((lb[:,0]>=8) & (lb[:,1]>=2)):
        pruned[j] += ways*remaining_ways[j]
    elif j == len(sizes):
        leaves.append((ids,ways))
    else:
        for i,(_,rows) in enumerate(types[sizes[j]]):
            search(j+1,g+gains[j][i],ids+(i,),ways*len(rows))

search(0,suffix[-1],(),1)
assert sum(pruned.values()) + sum(w for _,w in leaves) == remaining_ways[0]
print("P,Q,score:",P,Q,9*P-2*Q,"height-zero occupancies:",len(occ))
print("height order:",heights,"total realizations:",remaining_ways[0])
print("realizations excluded by branch depth:",sorted(pruned.items()))
print("surviving signature tuples:",len(leaves),
      "surviving point realizations:",sum(w for _,w in leaves))
for ids,w in leaves[:50]:
    print(ids,w)
```
