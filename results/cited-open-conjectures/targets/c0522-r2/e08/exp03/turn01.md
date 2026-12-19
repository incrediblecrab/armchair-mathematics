```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

E = list(combinations(range(6), 2))
idx = {e:i for i,e in enumerate(E)}
p = (0,2,1,3,5,4)  # (12)(45), on 0,...,5
def image(e,p):
    return idx[tuple(sorted(p[v] for v in e))]
orbits = sorted({tuple(sorted({i,image(e,p)})) for i,e in enumerate(E)})
disjoint = np.array([[not set(e).intersection(f) for f in E] for e in E], dtype=int)
triples = [t for t in combinations(range(15),3)
           if len({v for i in t for v in E[i]}) == 6]
stage = Counter()
qualified = set()
degree_hist = Counter()
for flags in product(range(2),repeat=9):
    O = [o for o,b in zip(orbits,flags) if b]
    I = sorted(i for o in O for i in o)
    if not 4 <= len(I) <= 9:
        continue
    size = np.array(list(map(len,O)))
    A = np.array(list(product(range(1,6), repeat=len(O))), dtype=int)
    A = A[A @ size == 18]
    stage['weight/support'] += len(A)
    if not len(A) or not any(set(t).issubset(I) for t in triples):
        continue
    stage['triangle'] += len(A)
    reached = {I[0]}
    while True:
        more = reached | {j for j in I if any(not disjoint[i,j] for i in reached)}
        if more == reached: break
        reached = more
    if len(reached) != len(I): continue
    stage['connected triangle'] += len(A)
    M = np.zeros((len(A),15),dtype=int)
    for col,o in enumerate(O):
        for i in o: M[:,i] = 2*A[:,col]
    delta = 35-(M @ disjoint[:,I]).max(axis=1)
    for row,d in zip(M[delta>=20], delta[delta>=20]):
        qualified.add(tuple(map(int,row)))
        degree_hist[int(d)] += 1
print("pair order:", E, "orbits:", orbits)
print("labeled filters:", dict(stage), "degree-qualified:", len(qualified), dict(degree_hist))

maps = np.array([[image(e,q) for e in E] for q in permutations(range(6))])
classes = {}
todo = qualified.copy()
while todo:
    m = min(todo)
    orbit = set(map(tuple,np.array(m)[maps].tolist()))
    classes[m] = len(orbit & todo)
    todo -= orbit

# A bridge-feasible half needs 16 further copies internal to a partition
# separating the two terminals (parallel) or all three (nonparallel).
def capacity(m, terminals):
    others = sorted(set(range(6))-set(terminals))
    best = 0
    for extra in product(range(len(terminals)),repeat=len(others)):
        b = dict(zip(terminals,range(len(terminals))))
        b.update(zip(others,extra))
        best = max(best,sum(x for x,(u,v) in zip(m,E) if b[u]==b[v]))
    return best

hist = Counter()
survivors = []
for m,n in classes.items():
    I = [i for i,x in enumerate(m) if x]
    par = [capacity(m,E[i]) for i in I]
    non = [capacity(m,tuple(sorted(set(E[i])|set(E[j]))))
           for i,j in combinations(I,2) if not disjoint[i,j]]
    miss = (sum(x<16 for x in par),sum(x<16 for x in non))
    hist[miss] += 1
    if miss==(0,0):
        survivors.append((''.join(str(x//2) for x in m),n))
print("root isomorphism classes:",len(classes))
print("classes by (#parallel types failing capacity, #nonparallel pairs failing capacity):",sorted(hist.items()))
print("surviving classes:",len(survivors),"labeled:",sum(n for _,n in survivors))
print("first 100 survivors (half-multiplicity strings in pair order, labeled count):",survivors[:100])
```
