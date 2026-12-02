```python
import itertools as it
import math, os, shutil, tempfile, time
from collections import Counter
import numpy as np
import networkx as nx

work = tempfile.mkdtemp(prefix="oct_two_seams_")
print("WORK", work, flush=True)
start = time.monotonic()
pairs = list(it.combinations(range(3), 2))
E = [(i,j) for i,j in it.combinations(range(6),2)
     if i%3 != j%3 and j >= 3]
assert len(E) == 9
# Digit 5 means "unrestricted". A core edge of length >=6 cannot lie
# on an odd cycle of length <=7: its alternative path has >=2 edges.
lengths = (1,2,3,4,5,8)
colors = [x for x in range(128) if x.bit_count()==3]
def venn(A):
    return tuple(sum(tuple((x>>q)&1 for x in A)==b for q in range(7))
                 for b in it.product(range(2),repeat=3))
reps = {}
for b in colors:
    for c in colors:
        a = (7,b,c)
        reps.setdefault(venn(a), a)
corners = [reps[v] for v in sorted(reps)]
print("private edges",E,"ordered corner orbits",len(corners),flush=True)
B = np.array(list(it.product(colors,repeat=3)),dtype=np.uint8).T
pc = np.array([i.bit_count() for i in range(128)],dtype=np.uint8)
S = np.zeros(4**9,dtype=np.uint64)
for r,A in enumerate(corners):
    V = list(A)+list(B)
    code = np.zeros(B.shape[1],dtype=np.int32)
    for i,j in E:
        code = 4*code + pc[V[i]&V[j]]
    S[code] |= np.uint64(1<<r)
S = S.reshape((4,)*9)
# Exact existential projection over all three private 3-sets.
allowed = ((0,),(2,3),(0,1),(1,2,3),(0,1,2),(0,1,2,3))
for axis in range(9):
    x = np.moveaxis(S,axis,0)
    S = np.moveaxis(np.stack([np.bitwise_or.reduce([x[t] for t in ts],axis=0)
                                for ts in allowed]),0,axis)
S = np.ascontiguousarray(S)
print("extension table complete",round(time.monotonic()-start,1),flush=True)

# Compute truncated boundary parity distances for sorting caps.
# When the private graph has no short odd cycle, any walk of length <=7
# can be reduced to a simple path of the same parity by removing backtracks
# and even closed subwalks.
G = nx.Graph(E)
edge_id = {e:i for i,e in enumerate(E)}
L = [np.array(lengths,dtype=np.uint8).reshape((1,)*i+(6,)+(1,)*(8-i))
     for i in range(9)]
def pathsum(p):
    return sum(L[edge_id[tuple(sorted(e))]] for e in zip(p,p[1:]))
shape = (6,)*9
good = np.ones(shape,dtype=bool)
cycles = set()
for i,j in E:
    G.remove_edge(i,j)
    for p in nx.all_simple_paths(G,i,j):
        cycles.add(tuple(sorted(edge_id[tuple(sorted(e))] for e in zip(p+[i],(p+[i])[1:]))))
    G.add_edge(i,j)
for cyc in cycles:
    d = sum(L[e] for e in cyc)
    good &= (d>=9)|((d&1)==0)
metric = np.zeros(shape,dtype=np.uint16)
for i,j in pairs:
    ev = np.full(shape,8,dtype=np.uint8)
    od = np.full(shape,7,dtype=np.uint8)
    for p in nx.all_simple_paths(G,i,j):
        d = pathsum(p)
        np.minimum(ev,np.where((d&1)==0,d,8),out=ev)
        np.minimum(od,np.where((d&1)==1,d,7),out=od)
    assert ev.min()>=2 and od.min()>=3
    # pair digit 3*((even-2)//2)+(odd-3)//2, sentinel even=8, odd=7.
    metric *= 12
    metric += 3*((ev-2)//2)+(od-3)//2
del ev,od
print("eligible private caps",np.count_nonzero(good),"of",6**9,flush=True)

# A library row is (metric, exact orbit mask, representative base-6
# length code, number of labeled assignments). Seam edges belong to the
# center and have not yet been constrained.
sf,mf,gf = S.ravel(),metric.ravel(),good.ravel()
states = {}
for lo in range(0,len(sf),6**6):
    hi = lo+6**6
    take = np.flatnonzero(gf[lo:hi])
    key = (mf[lo:hi][take].astype(np.uint64)<<np.uint64(len(corners))) | sf[lo:hi][take]
    u,first,cnt = np.unique(key,return_index=True,return_counts=True)
    for z,rep,n in zip(u.tolist(),(lo+take[first]).tolist(),cnt.tolist()):
        if z in states:
            states[z][1] += n
        else:
            states[z] = [rep,n]
mask = (1<<len(corners))-1
rows = sorted((z>>len(corners),z&mask,rep,n) for z,(rep,n) in states.items())
np.savez(os.path.join(work,"caps.npz"),rows=np.array(rows,dtype=np.uint64),
         E=E,corner=corners,lengths=lengths)
np.save(os.path.join(work,"extensions.npy"),S)
print("metrics",len({r[0] for r in rows}),"distinct masks",len({r[1] for r in rows}),
      "joint states",len(rows),"orbit count histogram (states)",
      sorted(Counter(int(s).bit_count() for m,s,rep,n in rows).items()))
print("elapsed",round(time.monotonic()-start,1))
```
