```python
from collections import Counter
from itertools import combinations
from functools import lru_cache

# The five-block certificate gives the exact target when the occupied
# clique number is five. Check which lower-clique boundary faces need
# more than the direct proper-coloring PSD certificate.
n = 17
F = (1 << n) - 1
def rot(x,k):
    return ((x << k) & F) | (x >> (n-k))
def rev(x):
    return int(format(x,"017b")[::-1],2)
def can(x):
    return min(rot(y,k) for y in (x,rev(x)) for k in range(n))
def vertices(s):
    return [i for i in range(n) if (s>>i)&1]
def adj(i,j):
    return 3 <= abs(i-j) <= 14
nb = [sum(1<<j for j in range(n) if adj(i,j)) for i in range(n)]
omega = bytearray(F+1)
chi = bytearray(F+1)
triples = [rot(7,k) for k in range(n)]
for s in range(1,F+1):
    bit = s & -s
    i = bit.bit_length()-1
    omega[s] = max(omega[s^bit],1+omega[s&nb[i]])
    # Every independent set is contained in three consecutive residues.
    chi[s] = 1+min(chi[s&~b] for b in triples if b&bit)
def maximal(s):
    return all(omega[s|1<<j]>omega[s] for j in range(n) if not (s>>j)&1)
reps = sorted({can(s) for s in range(1,F) if omega[s]<5 and maximal(s)})
print("maximal support orbits by (clique,chi,size):",
      sorted(Counter((omega[s],chi[s],s.bit_count()) for s in reps).items()))
print("all faces with clique < 5 by (clique,chi):",
      sorted(Counter((omega[s],chi[s]) for s in range(1,F) if omega[s]<5).items()))
for s in reps:
    if omega[s] == chi[s]:
        continue
    vs = vertices(s)
    gaps = [(vs[(j+1)%len(vs)]-v)%n for j,v in enumerate(vs)]
    # For bounding s+ by the block witness, splitting or deleting
    # nonedges in a proper coloring doesn't affect its validity. For
    # the imperfect faces identify all cyclic partitions having only
    # one conflicting pair, and inspect its possible locations.
    r = omega[s]
    good = set()
    for div in combinations(range(len(vs)),r):
        cls = [sum(d<=j for d in div)%r for j in range(len(vs))]
        inside = [(vs[i],vs[j]) for i,j in combinations(range(len(vs)),2)
                  if cls[i]==cls[j] and adj(vs[i],vs[j])]
        if len(inside)==1:
            good.add(inside[0])
    print("imperfect maximal face",s,"r",r,"cyclic gaps",gaps,
          "possible sole internal pairs",len(good))
```
