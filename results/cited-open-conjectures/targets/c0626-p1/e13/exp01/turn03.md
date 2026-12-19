```python
from itertools import product, combinations
from collections import Counter
import networkx as nx
import numpy as np

# Use the common transverse quotient Y=G/B, where B is the
# five-dimensional direction space of the six independent doubles.
# For v in B/L, the 14-term failure table must project onto Y.
odd = [(0,1),(0,1,2,3),(0,1,3,9),(0,1,2,3,4,9),
       (0,1,2,3,6,9),(0,1,2,3,4,5,6,9),(0,1,2,3,4,5,6,7,8,9),
       (0,1,2,3,4,5,9,10),(0,1,3,7,9,10),(0,1,3,4,6,9,10,11),
       (0,1,2,3,4,9,10,12),(0,1,2,3,6,9,10,12),(0,1,3,9,12,14),
       (0,1,3,9,13,17)]
def affine(r):
    n = 3**r
    p = 3**np.arange(r,dtype=np.int16)
    v = np.arange(n,dtype=np.int16)[:,None]//p%3
    c = v[np.array(list(product(range(1,n),repeat=r)))]
    lin = ((v[None,:,:] @ c)%3) @ p
    lin = lin[np.all(np.sort(lin,axis=1)==np.arange(n),axis=1)]
    add = ((v[:,None]+v[None,:])%3) @ p
    return v,np.concatenate([add[t,lin].astype(np.uint8) for t in range(n)])
v,A = affine(3)
y,E = affine(2)
sub = ((v[:,None]-v[None,:])%3) @ np.array([1,3,9])
unit = 32**np.arange(9,dtype=np.int64)
proj = []
for k in v[1:]:
    if k[np.flatnonzero(k)[0]]!=1: continue
    a = v[1:][v[1:] @ k % 3 == 0]
    b = next(b for b in a if np.any((b-a[0])%3) and np.any((b+a[0])%3))
    proj.append(unit[v @ a[0]%3 + 3*(v @ b%3)])
proj = np.array(proj)
raw = set()
num = 0
for o in odd:
    a = A[np.all(np.sort(A[:,o],axis=1)==o,axis=1)]
    frontier = {()}
    for depth in range((14-len(o))//2):
        new = set()
        pw = 32**np.arange(depth,-1,-1,dtype=np.int64)
        for pairs in frontier:
            pts = o+pairs+pairs
            h = len(pts)//2
            d = np.zeros((h+1,27),dtype=bool)
            d[0,0]=1
            for x in pts:
                d[1:] |= d[:-1][:,sub[:,x]]
            t = int(((2*v[list(pts)].sum(axis=0))%3) @ [1,3,9])
            assert not d[h,t]
            for x in np.flatnonzero(~d[h-1,sub[t]]):
                im = np.sort(a[:,pairs+(int(x),)],axis=1)
                new.add(tuple(map(int,im[np.argmin(im @ pw)])))
        frontier = new
    num += len(frontier)
    for pairs in frontier:
        raw.update(map(int,proj[:,o+pairs+pairs].sum(axis=1)))
assert num==700
images = unit[E]
def decode(w):
    return (w//unit)%32
allowed = set()
for w in raw:
    if w not in allowed:
        allowed.update(map(int,images @ decode(w)))
print("labeled fourteen-term Y-profiles compatible with a failure:",len(allowed),flush=True)

# For each pair of within-layer differences, find out whether some
# matching makes them nonzero and parallel in B/L.  B is the
# sum-zero subspace of F_3^6; projection is by matched pair sums.
V = np.array([x for x in product(range(3),repeat=6) if sum(x)%3==0
              and any(x) and next(t for t in x if t)!=2],dtype=int)
def match(seq):
    if not seq:
        yield ()
    else:
        for i in range(1,len(seq)):
            for rest in match(seq[1:i]+seq[i+1:]):
                yield ((seq[0],seq[i]),)+rest
compatible = np.zeros((121,121),dtype=bool)
for m in match(tuple(range(6))):
    z = np.array([(V[:,i]+V[:,j])%3 for i,j in m]).T
    eq = np.all(z[:,None]==z[None,:],axis=2)
    op = np.all((z[:,None]+z[None,:])%3==0,axis=2)
    compatible |= np.any(z,axis=1)[:,None] & (eq|op)
assert compatible.diagonal().all()
graph = nx.from_numpy_array(~compatible)
cliques = Counter(map(len,nx.find_cliques(graph)))
omega = max(cliques)
print("121 difference directions; incompatible edges:",graph.number_of_edges(),
      "maximal incompatible cliques by size:",sorted(cliques.items()),flush=True)

# Every distinct W supplies floor(p_y/2) disjoint within-layer pairs
# in cell y. For every two such pair slots, forbid compatible directions
# if subtracting their four points gives an impossible Y-profile.
seen=set()
stats=Counter()
ranked=Counter()
weights=Counter()
examples=[]
def profiles(rem,k,bound,prefix):
    if k==1:
        if rem<=bound: yield prefix+(rem,)
        return
    for i in range(max(0,rem-(k-1)*bound),min(bound,rem)+1):
        yield from profiles(rem-i,k-1,bound,prefix+(i,))
for b in range(2,19):
    for p in profiles(18-b,8,b,(b,)):
        if any(np.array(p) @ y % 3): continue
        w = int(unit @ p)
        if w in seen: continue
        orbit = set(map(int,images @ p))
        seen.update(orbit)
        slots=[i for i in range(9) for _ in range(p[i]//2)]
        F=nx.Graph()
        F.add_nodes_from(range(len(slots)))
        for i,j in combinations(range(len(slots)),2):
            if w-2*int(unit[slots[i]]+unit[slots[j]]) not in allowed:
                F.add_edge(i,j)
        f=max(map(len,nx.find_cliques(F)))
        label="excluded" if f>omega else "open"
        stats[label]+=1
        weights[label]+=len(orbit)
        ranked[f]+=1
        if label=="excluded" and len(examples)<5: examples.append((p,f))
# Character orthogonality for unrestricted length-18 histograms:
# nonidentity characters contribute [z^18](1-z^3)^(-3).
from math import comb
assert sum(weights.values())==(comb(26,8)+8*comb(8,2))//9
print("transverse profile orbits by largest forbidden clique:",sorted(ranked.items()))
print("joint disjoint-pair clique test (orbits / labeled profiles):",
      [(s,stats[s],weights[s]) for s in ("excluded","open")])
print("first exclusions (18 singleton counts in base-3 order, clique):",examples)
```
