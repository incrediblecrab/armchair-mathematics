```python
import itertools as it
from collections import Counter
import numpy as np

def parity_dist(n, paths, batch):
    D = np.full((2*n, 2*n, batch), 99, dtype=np.int16)
    for i in range(2*n):
        D[i,i] = 0
    for u,v,parity,length in paths:
        for p in (0,1):
            a,b = 2*u+p, 2*v+(p^parity)
            D[a,b] = D[b,a] = np.minimum(D[a,b], length)
    for w in range(2*n):
        np.minimum(D, D[:,w,None,:] + D[None,w,:,:], out=D)
    return D

P = [0,4,5,6,7,8,9,2]
Q = [1,10,11,12,13,14,15,3]
center_edges = [(0,1),(1,2),(2,3),(3,0)] + list(zip(P,P[1:])) + list(zip(Q,Q[1:]))
rims = [P+[1], P+[3], Q+[0], Q+[2]]
S = [sum(1<<((3*i+j)%7) for j in range(3)) for i in range(7)]
h = [0]*16
for path,offset in [(P,0),(Q,1)]:
    for i,v in enumerate(path):
        h[v] = S[(i+offset)%7]
assert all(x.bit_count()==3 for x in h)
assert all(not(h[u]&h[v]) for u,v in center_edges)
D = parity_dist(16, [(u,v,1,1) for u,v in center_edges], 1)
print("center odd girth:", min(int(D[2*i,2*i+1,0]) for i in range(16)))
print("center independent sets, each mass 1:",
      [[v for v in range(16) if h[v]>>j&1] for j in range(7)])

def sig(a,b,c):
    return ((a&b).bit_count(), (b&c).bit_count(), (c&a).bit_count(), (a&b&c).bit_count())

shapes = [(3,3,3),(2,3,4)]
seen = {g:Counter() for g in shapes}
for rim in rims:
    perface = Counter()
    for marks in it.combinations(range(9),3):
        for (i,j,k),direction in it.product(it.permutations(marks),(1,-1)):
            gaps = tuple((direction*(b-a))%9 for a,b in [(i,j),(j,k),(k,i)])
            if gaps in seen:
                seen[gaps][sig(h[rim[i]],h[rim[j]],h[rim[k]])] += 1
                perface[gaps] += 1
                break
    assert [perface[g] for g in shapes] == [3,18]
print("actual seam signatures of the single center coloring:", seen)

boundary = [(0,1),(1,2),(0,2)]
edges = [e for e in it.combinations(range(6),2)
         if e not in boundary and e not in [(0,3),(1,4),(2,5)]]
N = 4**9
digits = ((np.arange(N)[:,None] >> np.arange(16,-1,-2)) & 3).astype(np.int16)
cols = [x for x in range(128) if x.bit_count()==3]
ix = np.full(128,-1,dtype=np.int16)
ix[cols] = np.arange(35)
trips = np.array(list(it.product(cols,repeat=3)), dtype=np.int16)
pop = np.array([x.bit_count() for x in range(128)],dtype=np.int32)
reps = {}
for a,b,c in it.product(cols,repeat=3):
    reps.setdefault(sig(a,b,c),(a,b,c))

# Exact disjointness walks, independently of the overlap inequalities.
A = (np.bitwise_and.outer(cols,cols)==0)
walk = [np.eye(35,dtype=bool)]
for _ in range(8):
    walk.append(walk[-1] @ A)
walk = np.stack(walk)

counts = []
for gaps in shapes:
    good = []
    for lo in range(0,N,2048):
        r = digits[lo:lo+2048]
        paths = [(u,v,d%2,d) for (u,v),d in zip(boundary,gaps)]
        for j,(u,v) in enumerate(edges):
            paths.extend([(u,v,0,8-2*r[:,j]), (u,v,1,1+2*r[:,j])])
        D = parity_dist(6,paths,len(r))
        og = np.minimum.reduce([D[2*i,2*i+1] for i in range(6)])
        live = np.flatnonzero(og>=9)
        assert np.all(og[live]==9)
        # Verify the full parity-distance interface, not just disk-local odd girth.
        for (u,v),d in zip(boundary,gaps):
            for length in (d,9-d):
                assert np.all(D[2*u,2*v+length%2,live]==length)
        good.extend(lo+live)
    good = np.array(good)
    counts.append(len(good))
    norbits = 0
    for s,outer in reps.items():
        if not all(walk[d,ix[outer[u]],ix[outer[v]]] for (u,v),d in zip(boundary,gaps)):
            continue
        norbits += 1
        V = list(outer) + list(trips.T)
        code = np.zeros(len(trips),dtype=np.int32)
        for u,v in edges:
            code = 4*code + pop[V[u]&V[v]]
        witness = np.full(N,-1,dtype=np.int32)
        witness[code] = np.arange(len(trips))
        for j in range(9):
            z = witness.reshape(4**j,4,-1)
            np.copyto(z[:,1:,:], z[:,:-1,:].copy(), where=z[:,1:,:]<0)
        assert np.all(witness[good]>=0)
        inner = trips[witness[good]]
        V = list(outer) + list(inner.T)
        for j,(u,v) in enumerate(edges):
            r = digits[good,j]
            a,b = ix[V[u]],ix[V[v]]
            assert np.all(walk[8-2*r,a,b] & walk[1+2*r,a,b])
        # These six 3-sets define seven unit-mass atoms on the six terminals.
        # Check all eight boundary masses against every actual marked triple of this orbit.
        def atoms(row):
            a,b,c = row
            return Counter(((a>>j)&1, (b>>j)&1, (c>>j)&1) for j in range(7))
        for row in it.product(set(h),repeat=3):
            if sig(*row)==s:
                assert atoms(row)==atoms(outer)
    assert norbits==5
    print(gaps, "eligible:",len(good),"disk/orbit witnesses checked:",norbits*len(good),
          "all preserve both rim distances between every two marks",flush=True)

choices = 3*counts[0]+18*counts[1]
print("labeled choices per face:",choices,"ordered four-face choices:",choices**4)
```
