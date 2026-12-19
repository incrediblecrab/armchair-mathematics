```python
import os
for s in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[s] = "1"

import time
from itertools import combinations
from collections import defaultdict, Counter
import networkx as nx
import numpy as np

start = time.monotonic()
end = start + 235

def adjacent_pair(mask, rows):
    while mask:
        bit = mask & -mask
        mask ^= bit
        if rows[bit.bit_length()-1] & mask:
            return True
    return False

def maximal(rows):
    for i, j in combinations(range(len(rows)), 2):
        if not (rows[i] >> j) & 1 and not adjacent_pair(rows[i] & rows[j], rows):
            return False
    return True

def extend(parents, n, limit):
    # For any maximal graph X, take v of minimum degree and extend X-v to
    # a maximal K4-free F. Every added edge lies in S=N_X(v), and X[S]
    # is maximal triangle-free within F[S]. Enumerate these possibilities.
    k = n-1
    buckets = defaultdict(list)
    out = []
    for F in parents:
        for S in range(1 << k):
            if time.monotonic() > limit:
                return None
            deg = S.bit_count()
            if deg > 2*n//3:
                continue
            if any(F[i].bit_count()+((S>>i)&1) < deg for i in range(k)):
                continue
            if any(not adjacent_pair(S & F[i], F)
                   for i in range(k) if not ((S>>i)&1)):
                continue
            inside = [i for i in range(k) if (S>>i)&1]
            pairs = [(i,j) for i,j in combinations(inside,2) if (F[i]>>j)&1]
            ids = {e:1<<t for t,e in enumerate(pairs)}
            triangles = [ids[i,j]|ids[j,l]|ids[i,l]
                         for i,j,l in combinations(inside,3)
                         if (i,j) in ids and (j,l) in ids and (i,l) in ids]
            stack, visited = [0], set()
            while stack:
                cut = stack.pop()
                if cut in visited:
                    continue
                visited.add(cut)
                tri = next((t for t in triangles if not (t & cut)), 0)
                if tri:
                    while tri:
                        bit = tri & -tri
                        tri ^= bit
                        stack.append(cut|bit)
                    continue
                # Minimal triangle-hitting sets only.
                forced = {t & cut for t in triangles if (t & cut).bit_count()==1}
                if len(forced) != cut.bit_count():
                    continue
                R = [r | (((S>>i)&1)<<k) for i,r in enumerate(F)] + [S]
                for t,(i,j) in enumerate(pairs):
                    if (cut>>t)&1:
                        R[i] ^= 1<<j
                        R[j] ^= 1<<i
                if any(r.bit_count()<deg for r in R) or not maximal(R):
                    continue
                ds = [r.bit_count() for r in R]
                sig = tuple(sorted((ds[i],tuple(sorted(ds[j] for j in range(n)
                                                        if (R[i]>>j)&1)))
                                   for i in range(n)))
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from((i,j) for i,j in combinations(range(n),2)
                                 if (R[i]>>j)&1)
                if not any(nx.is_isomorphic(G,H) for H in buckets[sig]):
                    buckets[sig].append(G)
                    out.append(tuple(R))
    return out

def threecolor_masks(F):
    k = len(F)
    masks = range(1<<k)
    ind = [s for s in masks if not adjacent_pair(s,F)]
    # Build exactly the unions of up to three independent sets.
    two = {a|b for i,a in enumerate(ind) for b in ind[i:]}
    three = {a|b for a in two for b in ind}
    full = (1<<k)-1
    if full in three:
        return None
    return [s for s in three if all(s|(1<<i) not in three
                                     for i in range(k) if not (s>>i)&1)]

def setup(F):
    hs = threecolor_masks(F)
    if hs is None:
        return None
    k = len(F)
    A = np.array([[(r>>i)&1 for i in range(k)] for r in F],dtype=np.int64)
    M = []
    for s in hs:
        keep = np.array([(s>>i)&1 for i in range(k)])
        M.append(4-9*A+3*A*keep[:,None]*keep)
    return A,M

def gram(A,w):
    # For every subgraph X of A and every w, s+(X_w) is bounded by the
    # squared Frobenius norm after adding any PSD matrix to its adjacency.
    # Maximize that squared norm edge-by-edge over ALL subgraphs of A.
    d = np.sqrt(w)
    lam,U = np.linalg.eigh(d[:,None]*A*d)
    neg = lam < 0
    scale = 32
    T = np.rint(scale*U[:,neg]*np.sqrt(-lam[neg])/d[:,None]).astype(np.int64)
    K = T@T.T
    den = scale**4
    return 4*den - 9*(K*K + A*np.maximum(0,den+2*scale**2*K))

def cover(A,Ms,b,bits,nodecap):
    k = len(A)
    unit = 8
    stack = [(np.full(k,unit),np.full(k,b*unit))]
    ct = Counter()
    constant = gram(A,np.ones(k))

    while stack and ct["nodes"]<nodecap and time.monotonic()<end:
        low,high = stack.pop()
        ct["nodes"]+=1
        width = high-low
        mid = high+low
        corners = low + bits*width
        # Exact multiaffine interpolation of the diagonal-corrected quadratic:
        # p(x) >= min_corner p - sum_i max(M_ii,0)*(high_i-low_i)^2/4.
        def test(M):
            assert 5*k*k*int(np.max(np.abs(M)))*int(max(high))**2 < 2**62
            v = np.einsum("ij,ij->i",corners@M,corners)
            j = int(np.argmin(v))
            loss = int(np.maximum(0,M.diagonal())@(width*width))
            return 4*int(v[j])>=loss,corners[j]

        mats = sorted(Ms,key=lambda M:-int(mid@M@mid))
        for M in mats:
            passed,worst = test(M)
            if passed:
                ct["deletion"]+=1
                break
        else:
            passed,worst = test(constant)
            if not passed:
                M = gram(A,mid)
                passed,worst = test(M)
            if not passed:
                M = gram(A,worst)
                passed,worst = test(M)
            if passed:
                ct["PSD"]+=1
                continue
            if int(max(width))<2:
                return False,ct
            # Split the widest interval; degree breaks ties.
            j = int(np.argmax(width*(k+1)+A.sum(axis=1)))
            t = (low[j]+high[j])//2
            h,l = high.copy(),low.copy()
            h[j]=l[j]=t
            stack.extend(((low,h),(l,high)))
    return not stack,ct

parents = [(0,)]
families = {}
for k in range(2,12):
    result = extend(parents,k,start+95)
    if result is None:
        print("generation stopped at order",k,"incomplete order omitted",flush=True)
        break
    parents = result
    if k>=7:
        families[k] = result
    print("order",k,"nonisomorphic maximal K4-free templates",len(result),flush=True)

# Independent enumeration check using the atlas at the overlap order.
atlas = []
for G in nx.graph_atlas_g():
    if len(G)!=7 or any(len(c)>=4 for c in nx.find_cliques(G)):
        continue
    rows = tuple(sum(1<<j for j in G[i]) for i in range(7))
    if maximal(rows):
        atlas.append(G)
assert len(atlas)==len(families[7])
for F in families[7]:
    G = nx.Graph()
    G.add_nodes_from(range(7))
    G.add_edges_from((i,j) for i,j in combinations(range(7),2) if (F[i]>>j)&1)
    assert any(nx.is_isomorphic(G,H) for H in atlas)

for k,fs in families.items():
    if time.monotonic()>=end:
        break
    templates = [(F,setup(F)) for F in fs]
    hard = [(F,z) for F,z in templates if z is not None]
    bits = ((np.arange(1<<k)[:,None]>>np.arange(k))&1)
    print("order",k,"3-colorable templates",len(fs)-len(hard),
          "non-3-colorable",len(hard),flush=True)
    for b in (2,4,8):
        ct = Counter()
        unresolved = []
        for F,(A,Ms) in hard:
            if time.monotonic()>=end:
                break
            ok,stats = cover(A,Ms,b,bits,63 if b<=4 else 15)
            ct.update(stats)
            ct["certified templates" if ok else "unresolved templates"]+=1
            if not ok:
                unresolved.append(F)
        print("order, max/min weight ratio",k,b,"counts",dict(ct),
              "first unresolved adjacency bit rows",unresolved[:1],flush=True)
```
