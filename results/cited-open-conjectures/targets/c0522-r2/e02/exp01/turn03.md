```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product

# Enumerate ALL possible tight Tutte cuts for a typical seed edge a-t,
# up to the seed symmetries fixing a and t. This tests whether the edge
# could ever be forced in an accepted descent, not just in a sampled run.
a, t = 1, 10
V = range(20)
E = list(combinations(V, 2))
seed = frozenset((u,v) for u,v in E if not (u < 5 <= v < 10) or (u,v)==(0,5))
def edge(u,v):
    return (u,v) if u<v else (v,u)
degree = [sum(v in e for e in seed) for v in V]

# Exact Boolean matching recurrence, packed into an integer. Bit S is 1
# iff S is the vertex set of a matching. To include a new vertex j,
# match it to an unused neighbor i in a previously matchable set.
absent = []
for i in V:
    x = (1 << (1 << i))-1
    for j in range(i+1,20):
        x |= x << (1 << j)
    absent.append(x)
layer = [1]+[0]*10
ten = [0]
for j in V:
    for k in range(min(j+1,10),0,-1):
        layer[k] |= layer[k-1] << (1<<j)
    ten.append(layer[10])
def badmask(deleted,n):
    f = 1
    for j in range(n):
        h = 0
        for i in range(j):
            if (i,j) in seed and (i,j) not in deleted:
                h |= (f & absent[i]) << (1<<i)
        f |= h << (1<<j)
    return ten[n] & ~f

plant = frozenset([(i,j) for i in range(1,5) for j in (12,13)] +
                  [(i,j) for i in range(6,10) for j in (10,11)])
failed = badmask(plant,20)
m = (failed & -failed).bit_length()-1
print("failed nine-witness plant: number of bad ten-sets, first bad set:",
      failed.bit_count(),[v for v in V if (m>>v)&1],flush=True)
assert not badmask(frozenset(),20)
assert failed & (1 << sum(1<<v for v in (1,2,3,5,6,7,8,9,12,13)))

cells = ((0,), (2,3,4), (5,), (6,7,8,9), tuple(range(11,20)))
caps = tuple(map(len,cells))
@lru_cache(None)
def profiles(bound,n):
    return tuple(p for p in product(*(range(min(n,c)+1) for c in bound)) if sum(p)==n)
def tuples_for(shape, used=(), left=caps):
    j=len(used)
    if j==len(shape):
        yield used
        return
    for p in profiles(left, shape[j]-int(j<2)):
        if j>=3 and shape[j]==shape[j-1] and p<used[-1]:
            continue
        yield from tuples_for(shape,used+(p,),tuple(c-x for c,x in zip(left,p)))

# After removing s vertices, parity gives >=s+2 odd components.
# Merge odd components in triples and absorb even components to obtain
# s+2 odd groups, keeping the endpoints of the unique crossing edge
# separate (indeed a matchable pre-deletion set gives exactly s+2 odd
# components). Conversely any such cut with sole crossing edge a-t
# forces a-t if all ten-sets are matchable.
shapes=set()
for s in range(5):
    for h in product(range(1,11-s,2),repeat=s+2):
        if sum(h)==10-s and tuple(sorted(h[2:]))==h[2:]:
            shapes.add(h)

checked=Counter()
viable=Counter()
charges=defaultdict(set)
cheap=Counter()
examples={}
allcost=set()
for shape in sorted(shapes):
    for prof in tuples_for(shape):
        offsets=[0]*5
        groups=[]
        for j,p in enumerate(prof):
            g=[a] if j==0 else [t] if j==1 else []
            for h,c in enumerate(p):
                g.extend(cells[h][offsets[h]:offsets[h]+c])
                offsets[h]+=c
            groups.append(tuple(g))
        deleted=frozenset(e for j,g in enumerate(groups) for prev in groups[:j]
                          for u in g for v in prev for e in (edge(u,v),)
                          if e!=(a,t) and e in seed)
        inc=Counter(v for e in deleted for v in e)
        if any(degree[v]-c<12 for v,c in inc.items()):
            continue
        checked[shape]+=1
        # The omitted suffix of T is universal in the maximal graph.
        # If a bad ten-set used a suffix vertex, replacing it by any
        # unselected prefix vertex could not turn it into a good set.
        n=11+offsets[4]
        if badmask(deleted,n):
            continue
        viable[shape]+=1
        ta=sum((v,t) in deleted for v in range(5))
        tb=sum((v,t) in deleted for v in range(5,10))
        aa=sum(u<5 and v<5 for u,v in deleted)
        bb=sum(5<=u<v<10 for u,v in deleted)
        crossT=sum(u<10<=v for u,v in deleted)
        charges[shape].add((ta,tb))
        allcost.add((ta,tb,aa+bb,crossT))
        if ta+tb<=2:
            cheap[(ta,tb)]+=1
            key=(ta,tb)
            if key not in examples or len(deleted)<examples[key][0]:
                examples[key]=(len(deleted),groups,sorted(deleted))
def pareto(points):
    return sorted(p for p in points if not any(q!=p and all(x<=y for x,y in zip(q,p))
                                                for q in points))
print("feasible degree-floor orbits, all-ten-matchable orbits:",sum(checked.values()),sum(viable.values()))
print("shape = (part of a, part of t, remaining parts); floor, viable, Pareto (missing t-A,t-B)")
for h in sorted(checked):
    print(h,checked[h],viable[h],pareto(charges[h]))
print("Pareto (missing t-A,t-B,internal A/B edges,total core-T edges):",pareto(allcost))
print("orbits with t missing <=2 core neighbors:",sorted(cheap.items()))
print("cheapest examples for these profiles (deleted count, odd groups, deleted seed edges):",examples)
```
