```python
from itertools import permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np

names = r"""I?LT]^u}W I@UmfZr~_ Isiu^AX{? I]l}fbaBw IMl~fQipW IMd~fQiJW IMk|fRFx_ IMl~fQiDw IMl^fRFz? Ikl~FaNl_ IMl~fRFi_ IKk}fRF\_ IKl\fRF\_ IMd~fRFj_ IMl~fRFsO IMl~fRFho IKl~fRFTo IMl~fRDhg IMlne^gVG IMl~E^gUg I]dne]kV?""".split()

# Check precisely the proper supports of the 21 tested cores. Do not
# assume the previously reported nine-cell boundary result.
bins = defaultdict(list)
counts = Counter()
for name in names:
    G = nx.from_graph6_bytes(name.encode())
    H = [sum(1<<j for j in G[i]) for i in range(10)]
    independent = [s for s in range(1024)
                   if not any((s>>i)&1 and s&H[i] for i in range(10))]
    two = {s|t for s in independent for t in independent}
    three = {s|t for s in two for t in independent}
    triangles = [sum(1<<i for i in q) for q in nx.enumerate_all_cliques(G) if len(q)==3]
    for s in range(1,1023):
        if s in three:
            counts["3-colorable"] += 1
            continue
        if not any(s&t==t for t in triangles):
            counts["triangle-free"] += 1
            continue
        cells = {}
        for i in range(10):
            if s>>i&1:
                cells.setdefault(H[i]&s,i)
        verts = list(cells.values())
        B = nx.convert_node_labels_to_integers(G.subgraph(verts).copy(),ordering="sorted")
        if not nx.is_connected(B) or not nx.is_connected(nx.complement(B)):
            counts["union/join"] += 1
            continue
        counts["residual incidences"] += 1
        key = (len(B),tuple(sorted((B.degree(i),tuple(sorted(B.degree(j) for j in B[i])))
                                  for i in B)))
        if not any(nx.is_isomorphic(B,C) for C in bins[key]):
            bins[key].append(B)
cores = sorted((nx.to_graph6_bytes(B,header=False).strip().decode()
                for bucket in bins.values() for B in bucket),key=lambda s:(s[0],s))
print("proper-support counts:",dict(counts),"total",sum(counts.values()),
      "residual isomorphism classes by size",dict(Counter(ord(s[0])-63 for s in cores)),flush=True)

@lru_cache(None)
def raychains(n):
    from math import factorial
    p = np.fromiter((i for t in permutations(range(n)) for i in t),
                    dtype=np.uint16,count=n*factorial(n)).reshape(-1,n)
    return np.bitwise_or.accumulate(np.left_shift(np.uint16(1),p),axis=1)

def cones(code):
    B = nx.from_graph6_bytes(code.encode())
    n = len(B)
    A = nx.to_numpy_array(B,nodelist=range(n),dtype=np.int64)
    R = ((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
    indep = [s for s,z in enumerate(R) if not (z@A@z)]
    two = {s|t for s in indep for t in indep}
    three = {s|t for s in two for t in indep}
    maximal = [s for s in sorted(three) if all((s|1<<i) not in three
               for i in range(n) if not (s>>i)&1)]
    E = np.eye(n,dtype=np.int64)
    F = np.ones(n,dtype=np.int64)
    K = []
    for s in maximal:
        lost = 1-R[s,:,None]*R[s,None,:]
        K.append(6*A+3*A*lost-4)
    for i in range(n):
        U = np.outer(F-E[i],A[i])
        K.append(9*(U+U.T)-8)
    # A rational Gram row excludes an entire order cone if all polarized
    # entries on its nested prefix rays are nonpositive.
    for z in [F]+[F+9*R[s] for s in maximal]:
        rt = np.sqrt(z/sum(z))
        d,U = np.linalg.eigh(rt[:,None]*A*rt)
        M = np.rint(64*U*np.sqrt(np.maximum(0,-d))/rt[:,None]).astype(np.int64)
        K.append(9*(4096*A+M@M.T)**2-4*64**4)
    bad = [R@k@R.T>0 for k in K if int(F@k@F)<=0]
    # Prefer low positive-entry counts; the ordering affects runtime only.
    bad.sort(key=lambda t:int(t.sum()))
    start = raychains(n)
    left = start
    for table in bad:
        if not len(left):
            break
        tiled = []
        for u in range(0,len(left),40000):
            P = left[u:u+40000]
            fail = np.zeros(len(P),dtype=bool)
            for i in range(n):
                for j in range(i,n):
                    fail |= table[P[:,i],P[:,j]]
            tiled.append(P[fail])
        left = np.vstack(tiled)
    return len(start),len(left)

start = monotonic()
tot = Counter()
unclosed = []
for k,s in enumerate(cores):
    if monotonic()-start>261:
        print("not yet screened:",cores[k:],flush=True)
        unclosed.extend(cores[k:])
        break
    a,b = cones(s)
    tot["cones"] += a
    tot["left"] += b
    if b:
        unclosed.append(s)
    if k%10==0 or b:
        print("class",k+1,s,a,b,flush=True)
print("totals",dict(tot),"residual graph6",unclosed,flush=True)
```
