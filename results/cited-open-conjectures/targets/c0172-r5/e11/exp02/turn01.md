```python
from itertools import product, permutations
from collections import defaultdict, Counter, deque
from pathlib import Path
import pickle, tempfile

C = range(4)
sat = [15 if m.bit_count() >= 3 else m for m in range(16)]

# A tile has cyclic corners a,b,c,d. The diagonal path runs from a to c;
# b and d see the entire path. Segment mark bits 1 and 2 tip its b and d faces.
# A row retains named corner colors and the four local open-neighborhood masks.
# Mask 15 means the demand is already met, not that four colors necessarily occur.
def dominates(u, v):
    return all((x & y) == y for x, y in zip(u, v))

def prune(rows):
    groups = defaultdict(set)
    for colors, masks in rows:
        groups[colors].add(masks)
    return frozenset((c, m) for c, ms in groups.items() for m in ms
                     if not any(n != m and dominates(n, m) for n in ms))

def legal(a, b, c, d, mark):
    return (not (mark & 1) or len({a,b,c}) == 3) and (
            not (mark & 2) or len({a,d,c}) == 3)

def initial(mark):
    rows = []
    for a,b,c,d in product(C, repeat=4):
        if not legal(a,b,c,d,mark):
            continue
        ac = (1<<a) | (1<<c)
        bd = (1<<b) | (1<<d)
        rows.append(((a,b,c,d), (15 if mark else sat[bd | (1<<c)],
                                  15 if mark & 1 else ac,
                                  15 if mark else sat[bd | (1<<a)],
                                  15 if mark & 2 else ac)))
    return prune(rows)

def extend(T, mark):
    rows = []
    for (a,b,c,d), (A,B,M,D) in T:
        for e in C:
            if not legal(c,b,e,d,mark):
                continue
            if not mark and sat[M | (1<<e)] != 15:
                continue
            rows.append(((a,b,e,d), (A, 15 if mark & 1 else sat[B | (1<<e)],
                    15 if mark else sat[(1<<b) | (1<<d) | (1<<c)],
                    15 if mark & 2 else sat[D | (1<<e)])))
    return prune(rows)

one = [initial(m) for m in C]
long = {}
queue = deque()
def discover(T, word):
    if T not in long:
        long[T] = word
        queue.append(T)

for m,n in product(C, repeat=2):
    discover(extend(one[m],n), (m,n))
while queue:
    T = queue.popleft()
    for m in C:
        discover(extend(T,m), long[T]+(m,))
print("long-tile closure by shortest word length:",
      sorted(Counter(map(len,long.values())).items()), flush=True)

def canonical(c):
    names = {}
    return tuple(names.setdefault(x,len(names)) for x in c) == c

# Orientation o sends local corner i to grid-cell corner i+o (mod 4).
types = []
for T, word in [(one[m],(m,)) for m in C] + list(long.items()):
    for o in (0,1):
        rows = []
        for c, m in T:
            c = c[-o:] + c[:-o]
            if canonical(c):
                rows.append((c,m[-o:] + m[:-o]))
        deg2 = frozenset((i+o)%4 for i,bit in ((1,1),(3,2))
                         if len(word)==1 and not (word[0] & bit))
        types.append(((o,word), rows, deg2))

ring = (0,1,2,3,7,11,15,14,13,12,8,4)
cells = [(v,v+1,v+5,v+4) for v in (0,1,2,4,5,6,8,9,10)]
gridcorners = {0,3,12,15}
def grouped(T):
    out = defaultdict(list)
    for c,m in T:
        out[c].append(m)
    return out

def included(A,B):
    return all(c in B and all(any(dominates(n,m) for n in B[c]) for m in ms)
               for c,ms in A.items())

cache = {}
def minimal_types(pathpos, cornerpos):
    key = pathpos, cornerpos
    if key in cache:
        return cache[key]
    unique = {}
    for label, rows, deg2 in types:
        T = prune((c,tuple(0 if i in pathpos or i in cornerpos else m[i]
                           for i in C)) for c,m in rows
                  if all(m[i].bit_count() >= (2 if i in deg2 else 3)
                         for i in cornerpos))
        unique.setdefault(T,label)
    minima = []
    for T,label in sorted(unique.items(), key=lambda p:(len(p[1][1]),p[1])):
        A = grouped(T)
        if any(included(B,A) for _,_,B in minima):
            continue
        minima = [(l,U,B) for l,U,B in minima if not included(A,B)]
        minima.append((label,T,A))
    cache[key] = [(l,T) for l,T,_ in minima]
    return cache[key]

placements = {}
for s in (0,2):  # midpoint of the nine-vertex path is a noncorner or a corner
    path = (ring+ring)[s:s+9]
    percell = []
    for cell in cells:
        exempt = frozenset(i for i,v in enumerate(cell) if v in path)
        lone = frozenset(i for i,v in enumerate(cell) if v in gridcorners-set(path))
        percell.append(minimal_types(exempt,lone))
    placements[s] = path, percell
    sizes = [len(t) for t in percell]
    import math
    print("path",path,"minimal tile counts",sizes,"ordered product",math.prod(sizes),
          flush=True)

# Independently audit both matching-failure diagnoses on every proper path trace,
# normalizing its first two colors to 0,1. No grid constraints used in this audit.
hist = Counter()
for tail in product(C,repeat=7):
    p = (0,1)+tail
    if any(x==y for x,y in zip(p,p[1:])):
        continue
    L = [set(C)-set(p[i:i+3]) for i in (0,2,4,6)]
    match = max(len(set(w)) for w in product(*L))
    pair = len(set.union(*L)) <= 2
    triple = any(sum(t=={c} for t in L)>=3 for c in C)
    assert (match<3) == (pair or triple)
    hist[match,pair,triple] += 1
print("proper traces by (maximum matching, union<=2, triple singleton):",
      sorted(hist.items()))

artifact = Path(tempfile.mkdtemp(prefix="fourfans-"))/"tables.pkl"
with artifact.open("wb") as f:
    pickle.dump((cells,placements),f)
print("table artifact",artifact,flush=True)
```
