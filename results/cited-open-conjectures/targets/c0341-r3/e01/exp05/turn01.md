```python
from itertools import product
import numpy as np

# Sector order: x_i x_{i+1}, y_i y_{i+1}, x_i y_i, y_i x_{i+1},
# H x_i, J y_i. Every path has private internal vertices.
S = np.array(list(product((1, 2, 3), repeat=6)), dtype=np.int8)
L = np.hstack((np.repeat(S, len(S), axis=0), np.tile(S, (len(S), 1))))
a, b = np.divmod(np.arange(len(L)), len(S))
nonconstant = a < b

def short_cycle_signatures(n):
    adj = [[] for _ in range(2*n+2)]
    for i in range(n):
        x, y = 2*i, 2*i+1
        u, v = 2*((i+1)%n), 2*((i+1)%n)+1
        for j, (s,t) in enumerate(((x,u),(y,v),(x,y),(y,u),(2*n,x),(2*n+1,y))):
            z = 6*(i%2)+j
            adj[s].append((t,z))
            adj[t].append((s,z))
    sig = set()
    for start in range(len(adj)):
        def visit(s, seen, edges):
            for t,z in adj[s]:
                if t == start and len(edges) >= 2:
                    sig.add(tuple(sorted(edges+(z,))))
                elif t > start and t not in seen and len(edges) < 4:
                    visit(t, seen|{t}, edges+(z,))
        visit(start, {start}, ())
    return sig

def eligible(sig):
    good = np.ones(len(L), dtype=bool)
    for indices in sig:
        length = sum(L[:,j] for j in indices)
        good &= (length > 5) | ((length % 2) == 0)
    return good

# Exact (5:2)-coloring screen on the two-sector quotient. A closed
# coloring here lifts for every repetition count, with no numerical LP.
colors = np.array([i for i in range(32) if i.bit_count()==2])
rel = np.where(colors[:,None]==colors, 2,
               np.where((colors[:,None]&colors)==0, 0, 1))
x,y,u,v = np.indices((10,)*4).reshape(4,-1)
T = np.zeros((3,)*12, dtype=bool)
for jrel in range(3):
    j = np.flatnonzero(rel[0]==jrel)[0]
    T[(rel[x,u],rel[y,v],rel[x,y],rel[y,u],rel[0,x],rel[j,y],
       rel[u,x],rel[v,y],rel[u,v],rel[v,x],rel[0,u],rel[j,v])] = True

# In the disjointness graph on two-subsets of [5], length 1 permits
# disjoint ends, length 2 intersecting ends (including equal), and
# length 3 unequal ends. Check these three relations directly.
D = (rel==0).astype(int)
for d, expected in enumerate((rel==0, rel!=0, rel!=2), 1):
    assert np.array_equal(np.linalg.matrix_power(D,d)>0, expected)
for axis in range(12):
    dis, one, eq = np.moveaxis(T,axis,0)
    T = np.moveaxis(np.stack((dis, one|eq, dis|one)),0,axis)
quotient_ok = T.ravel()
control = (2,2,2,3,1,1)
ci = np.where(np.all(S==control,axis=1))[0][0]
print("control two-sector quotient has (5:2)-coloring:", bool(T.reshape(729,729)[ci,ci]))

s4, s6, s8 = (short_cycle_signatures(n) for n in (4,6,8))
assert s6 == s8
# For n>=6 a base cycle of at most five edges cannot wind around the
# hub-free strip. If it uses one hub its remaining path has <=3 edges;
# if it uses both hubs it needs >=6 edges. Thus n=6 suffices thereafter.
for label, sig in (("m=2",s4),("m>=3",s6)):
    g = eligible(sig)
    unresolved = g & ~quotient_ok
    minimal = unresolved.reshape((3,)*12).copy()
    for j in range(12):
        sl = np.moveaxis(minimal,j,0)
        sl[2] &= ~np.moveaxis(unresolved.reshape((3,)*12),j,0)[0]
    mn = minimal.ravel()
    ids = np.flatnonzero(mn & (a<=b))
    ids = sorted(ids, key=lambda i:(int(L[i].sum()),i))
    print(label, "nonconstant necklaces",int(nonconstant.sum()),
          "eligible",int((g&nonconstant).sum()),
          "certified by quotient",int((g&nonconstant&quotient_ok).sum()),
          "unresolved",int((unresolved&nonconstant).sum()),
          "minimal unresolved incl constants up to rotation",len(ids))
    print("first minimal sector pairs:",[(tuple(map(int,L[i,:6])),tuple(map(int,L[i,6:]))) for i in ids[:8]])
```
