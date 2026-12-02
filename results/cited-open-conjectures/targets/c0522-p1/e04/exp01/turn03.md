```python
from itertools import product, combinations
from collections import Counter, defaultdict

# Audit both reductions independently of the SAT searches. In a deletion
# witness, restoring uv matches the half, so u,v lie in distinct odd
# components and there are exactly t+2 odd components after the barrier.
# Merge any even components into the first endpoint part.
V = range(20)
def shapes(t):
    for p in product(range(1,10,2), repeat=t+2):
        if sum(p)==10-t and tuple(sorted(p[2:]))==p[2:]:
            yield p

def cross(parts, gap):
    return {tuple(sorted((i,j))) for a,b in combinations(parts,2)
            for i in a for j in b if tuple(sorted((i,j)))!=gap}

def adjacency(edges):
    h = [0]*20
    for i,j in edges:
        h[i] |= 1<<j
        h[j] |= 1<<i
    return h

def vertices(mask):
    return (i for i in V if mask>>i & 1)

# c <= 3 since c(19-d) <= 6d for each vertex and d <= 7.
assert max(6*d//(19-d) for d in range(8))==3
audit = defaultdict(Counter)
survive = defaultdict(list)
for c,t in product(range(4),range(5)):
    for p in shapes(t):
        if p[0]>p[1]: continue
        parts = []
        off = 0
        for n in p:
            parts.append(tuple(range(off,off+n)))
            off += n
        u,v = 0,p[0]
        h = adjacency(cross(parts,(u,v)))
        deg = [x.bit_count() for x in h]
        if max(deg)>7:
            reason = "degree"
        elif (h[u]&h[v]).bit_count()>c:
            reason = "root common neighbors"
        elif any(deg[x]==7 and
                 sum(7-deg[w] for w in vertices(h[x])) < (20-off)*c
                 for x in range(off)):
            # Every outsider is a nonneighbor of saturated x and must
            # send c distinct edges into its already fixed neighborhood.
            reason = "saturated-neighborhood capacity"
        elif c==3:
            assert [d for d in range(8) if c*(19-d)<=6*d]==[7]
            # In a 7-regular realization, the sum of all codegrees at i
            # is 42. Its 12 nonneighbors contribute a baseline of 36.
            # A forced neighbor j contributes the whole lower bound L
            # to the excess; any other j contributes at least max(0,L-3)
            # whether or not its optional edge is present.
            excess = [sum((h[i]&h[j]).bit_count() if h[i]>>j & 1
                          else max(0,(h[i]&h[j]).bit_count()-3)
                          for j in V if i!=j) for i in V]
            reason = "regular codegree budget" if max(excess)>6 else "survives"
        else:
            reason = "survives"
        audit[c][reason] += 1
        if reason=="survives": survive[c].append((t,p))
for c in range(4):
    print("minimum codegree",c,"template audit",dict(audit[c]),
          "remaining",survive[c],flush=True)
assert all(t==0 and p in ((3,7),(5,5)) and c<=2
           for c,ss in survive.items() for t,p in ss)

# Audit the light-outsider reduction used for the formerly open 3+7
# branches. Enumerate *all* assignments of vertices to the retained
# odd parts, modulo permutations of the six ordinary B vertices and of
# the nine other outsiders. These two types are not assumed to be twins
# in the completed H. Vertices not selected can be exterior or barrier.
B = set(range(3,10))
O = set(range(10,20))
primary = cross([range(3),range(3,10)],(0,3))
classes = ((0,),(2,),(3,),tuple(range(4,10)),tuple(range(11,20)))
caps = tuple(map(len,classes))

def allocations(sizes):
    def rec(k,left,rows):
        if k==len(sizes):
            yield rows
            return
        n = sizes[k]
        # Enumerate multisets within a part, not orders.
        for n0,n2,n3 in product(*(range(min(n,left[j])+1) for j in range(3))):
            rem = n-n0-n2-n3
            for b in range(max(0,rem-left[4]), min(rem,left[3])+1):
                row = (n0,n2,n3,b,rem-b)
                yield from rec(k+1,tuple(x-y for x,y in zip(left,row)),rows+(row,))
    return rec(0,caps,())

counts = Counter()
light_shapes = Counter()
secondary = set()
for t in range(5):
    for p in shapes(t):
        sizes = (p[0]-1,p[1]-1)+p[2:]
        for rows in allocations(sizes):
            counts["placements"] += 1
            parts = [[1],[10]]+[[] for _ in range(t)]
            off = [0]*5
            for vs,row in zip(parts,rows):
                for i,n in enumerate(row):
                    vs.extend(classes[i][off[i]:off[i]+n])
                    off[i] += n
            edges = primary | cross(parts,(1,10))
            if (0,3) in edges or (1,10) in edges: continue
            h = adjacency(edges)
            if max(x.bit_count() for x in h)>7: continue
            if (h[0]&h[3]).bit_count()>1: continue
            # These are forced edges only. Dropping all other optional
            # edges maximizes feasibility of the upper-bound filters.
            w = len(B.intersection(vertices(h[10])))
            if w>3 or (w==3 and (0,10) in edges): continue
            counts["light placements passing necessary filters"] += 1
            light_shapes[t,p] += 1
            L = set(parts[0])-{1}
            W = set(parts[1])-{10}
            assert t==0 and len(W) in (4,6) and W<=B
            assert L<={0,3}|(O-{10}) and not (W&L)
            if w<=2:
                counts["passing with at most two forced B neighbors"] += 1
                secondary.add((len(W),3 in W,0 in L,3 in L))
expected = {(d,g,a,b) for d,g,a,b in product((4,6),(False,True),
                                               (False,True),(False,True))
            if not (a and g) and not (b and (g or d!=4))}
assert secondary<=expected and len(expected)==8
print("secondary-root placement audit",dict(counts),flush=True)
print("remaining oriented shapes",sorted(light_shapes.items()),flush=True)
print("necessary secondary-root types (|W|, 3 in W, 0 in L, 3 in L)",
      sorted(secondary),flush=True)
print("all covered by the eight UNSAT searches:",secondary<=expected,flush=True)
```
