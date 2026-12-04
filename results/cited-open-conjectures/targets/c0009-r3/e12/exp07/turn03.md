```python
from itertools import permutations, combinations, combinations_with_replacement, groupby
from collections import Counter
import math
import time
import numpy as np

start = time.monotonic()
names = "L0 L1 L2 L3 R0 R1 R2 R3 X1 X2 X3".split()
big = (0,1,2,4,5,6,8,9)
blue = np.zeros((11,11), dtype=bool)
for i,j in ([(i,4+j) for i in range(4) for j in range(4) if i!=j or i==0]
            + [(7+i,j) for i in (1,2,3) for j in (i,4+i)] + [(8,9),(9,10)]):
    blue[i,j] = blue[j,i] = True
red = ~blue

def ranks(words):
    x = np.asarray(words, dtype=np.uint16)
    l = np.ones_like(x)
    h = l.copy()
    for d in range(1,x.shape[1]):
        q = red[x[:,:-d],x[:,d:]]
        a = (h[:,d:]+1)*q
        b = (l[:,:-d]+1)*q
        np.maximum(l[:,:-d],a,out=l[:,:-d])
        np.maximum(h[:,d:],b,out=h[:,d:])
    return np.column_stack((l.max(1),h.max(1)))

# Independent exact peeling and rank-slack audits of the best split word.
z = [(4,9),(7,1),(6,1),(5,1),(10,1),(5,5),(6,1),(5,2),(8,9),(9,9),
     (5,1),(6,7),(2,3),(0,3),(2,1),(0,2),(1,6),(2,4),(0,1),
     (2,1),(1,2),(0,1),(3,1),(1,1),(0,2)]
seed = [c for c,k in z for _ in range(k)]
for t in (1,2,3,4,8):
    word = np.repeat(seed,t)
    print("scaled best split word",t,"target",30*t,"ranks",ranks([word])[0].tolist())
for first_right in (True,False):
    e = {(i,j) for i,j in combinations(range(75),2) if red[seed[i],seed[j]]}
    misses = []
    for p in range(1,30):
        right = first_right == bool(p%2)
        shortest = {}
        for i,j in e:
            v = j if right else i
            if v not in shortest or j-i < shortest[v][1]-shortest[v][0]:
                shortest[v] = (i,j)
        e.difference_update(shortest.values())
        misses.append(75-p-len(shortest))
    print("peel",first_right,"first pass exceeding total slack 2",
          next(i for i in range(1,30) if sum(misses[:i])>2),
          "misses",misses,"survivors",len(e))
    assert len(e)==sum(misses)-2

# Exhaust a split-run subfamily, rather than sampling: seven large classes
# contiguous on the core, the eighth arbitrarily distributed in the eight
# gaps. All singleton placements can be ignored whenever the core fails.
# Symmetries are used ONLY on the core; they need not lift to the full graph.
autos = []
for p in permutations(big):
    if all(blue[i,j]==blue[u,v]
           for (i,u),(j,v) in combinations(zip(big,p),2)):
        autos.append(dict(zip(big,p)))
seen = set()
reps = []
for base in permutations(big):
    if base in seen:
        continue
    orbit = set()
    for f in autos:
        x = tuple(f[c] for c in base)
        orbit.add(x)
        orbit.add((x[0],)+x[:0:-1])
    seen.update(orbit)
    reps.append((base,len(orbit)))
assert sum(m for _,m in reps)==math.factorial(8)
print("core automorphisms, distinguished-class/order orbits",len(autos),len(reps),flush=True)

def expand(base,counts):
    c = base[0]
    x = []
    for j in range(8):
        x.extend([c]*counts[j])
        if j<7:
            x.extend([base[j+1]]*9)
    return x

coregood = []
for k in range(0,len(reps),128):
    b = reps[k:k+128]
    rr = ranks([expand(x,[0]*8) for x,_ in b])
    coregood.extend((x,m) for (x,m),s in zip(b,rr.max(1)) if s<=30)
print("viable seven-run base orbits and raw count",len(coregood),
      sum(m for _,m in coregood),flush=True)

alloc = []
for g in combinations_with_replacement(range(8),9):
    u = tuple(g.count(i) for i in range(8))
    alloc.append(u)
A = np.array(alloc,dtype=np.uint8)
nrun = np.count_nonzero(A,axis=1)
assert len(A)==math.comb(16,7)
freq = Counter(map(int,nrun))
print("allocations by number of distinguished-class runs",sorted(freq.items()))

# Every feasible allocation is below its independently measured single-gap
# capacities, by deletion monotonicity. Check all remaining allocations.
covered = math.factorial(8)-sum(m for _,m in coregood)
survive = Counter()
candidates = []
evals = 0
done = 0
for base,m in coregood:
    if time.monotonic()-start>235:
        break
    caps = []
    for g in range(8):
        low,high=0,10
        while high-low>1:
            mid=(low+high)//2
            q=[0]*8
            q[g]=mid
            if max(ranks([expand(base,q)])[0])<=30:
                low=mid
            else:
                high=mid
        caps.append(low)
    ids=np.flatnonzero(np.all(A<=caps,axis=1))
    for k in range(0,len(ids),160):
        ii=ids[k:k+160]
        rr=ranks([expand(base,alloc[h]) for h in ii])
        evals+=len(ii)
        for h,r in zip(ii,rr):
            if max(r)<=30:
                nr=int(nrun[h])
                survive[nr]+=m
                if len(candidates)<8:
                    candidates.append((tuple(names[c] for c in base),alloc[h],r.tolist()))
    covered+=m
    done+=1
print("processed viable orbits",done,"of",len(coregood),
      "raw distinguished-class/base pairs covered",covered,"of",math.factorial(8),
      "full core ranks after capacity filter",evals)
for nr in sorted(freq):
    print("runs",nr,"raw layouts covered",covered*freq[nr],
          "with both core ranks <=30",survive[nr])
print("surviving representatives (split label first, fixed order, gap multiplicities, ranks):",
      candidates,flush=True)
```
