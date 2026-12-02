```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="cubic_chow_"))
source = r'''
import itertools, math
from functools import lru_cache
import networkx as nx
import numpy as np
import sympy as sp

t = sp.Symbol("t")

@lru_cache(None)
def subset_data(m):
    masks = np.arange(1 << m, dtype=np.int32)
    sizes = np.fromiter((i.bit_count() for i in range(1 << m)),
                        dtype=np.int8, count=1 << m)
    bits = 1 << np.arange(m, dtype=np.int32)
    return masks, sizes, bits

def signed_edges_and_orbits(G):
    n = len(G)
    assert set(G) == set(range(n)) and nx.is_connected(G)
    E = sorted(tuple(sorted(e)) for e in G.edges())
    index = {e:i for i,e in enumerate(E)}
    tree = nx.Graph()
    tree.add_nodes_from(G)
    uf = nx.utils.UnionFind()
    chords = []
    for i,(u,v) in enumerate(E):
        if uf[u] == uf[v]:
            chords.append(i)
        else:
            uf.union(u,v)
            tree.add_edge(u,v)
    cycles = []
    for i in chords:
        u,v = E[i]
        p = nx.shortest_path(tree,u,v)
        cycles.append([i] + [index[tuple(sorted(e))] for e in zip(p,p[1:])])
    q = 1 << len(chords)
    images = [set() for _ in range(q)]
    chordbit = {e:1<<j for j,e in enumerate(chords)}
    for perm in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        ei = [index[tuple(sorted((perm[u],perm[v])))] for u,v in E]
        # Evaluate each fundamental cycle's image on a tree-normalized signing.
        row = [sum(chordbit.get(ei[j],0) for j in c) for c in cycles]
        for s in range(q):
            a = sum(((s & w).bit_count() % 2) << j for j,w in enumerate(row))
            images[s].add(a)
    reps = [(s,len(im)) for s,im in enumerate(images) if s == min(im)]
    assert sum(mult for _,mult in reps) == q
    return E, chords, reps

def rank_closure(n,E,negative):
    m = len(E)
    masks,sizes,bits = subset_data(m)
    A = np.zeros((n,m),dtype=np.int16)
    for i,(u,v) in enumerate(E):
        A[u,i], A[v,i] = 1, (1 if negative >> i & 1 else 2)
    piv = []
    for j in range(m):
        k = len(piv)
        nz = np.flatnonzero(A[k:,j])
        if not len(nz):
            continue
        h = k+int(nz[0])
        A[[k,h]] = A[[h,k]]
        A[k] = (A[k]*A[k,j]) % 3
        c = A[:,j].copy()
        c[k] = 0
        A = (A-c[:,None]*A[k]) % 3
        piv.append(j)
    free = sorted(set(range(m))-set(piv))
    N = 3**len(free)
    digits = ((np.arange(N)[:,None] // (3**np.arange(len(free)))) % 3).astype(np.int16)
    words = np.zeros((N,m),dtype=np.int16)
    words[:,free] = digits
    words[:,piv] = (-digits @ A[:len(piv),free].T) % 3
    supp = (words != 0).astype(np.int32) @ bits
    cnt = np.bincount(supp,minlength=1<<m).astype(np.int32)
    for b in bits:
        z = cnt.reshape(-1,2,b)
        z[:,1] += z[:,0]
    # The kernel supported inside X has exactly 3^(|X|-rk X) words.
    logs = np.full(N+1,-1,dtype=np.int8)
    logs[3**np.arange(len(free)+1)] = np.arange(len(free)+1)
    null = logs[cnt]
    assert np.min(null) >= 0
    rk = sizes-null
    cl = masks.copy()
    for b in bits:
        rv = rk.reshape(-1,2,b)
        cl.reshape(-1,2,b)[:,0] |= (rv[:,0] == rv[:,1]).astype(np.int32)*b
    return rk,cl

def gamma(n,E,negative):
    m = len(E)
    masks,sizes,bits = subset_data(m)
    rk,cl = rank_closure(n,E,negative)
    r = int(rk[-1])
    flats = masks[cl == masks]
    levels = [flats[rk[flats] == k] for k in range(r+1)]
    pos = np.empty(len(masks),dtype=np.int32)
    for row in levels:
        pos[row] = np.arange(len(row),dtype=np.int32)
    # Chains have distinct labels, so m!/(m-r)! bounds every count.
    assert math.perm(m,r) < 2**63
    # State 0 allows the next comparison to be an ascent; state 1 forbids it.
    # At the top, state 1 rejects a last comparison that was an ascent.
    v0 = np.zeros((2,m,1),dtype=np.int64)
    v0[0,:,0] = 1
    v1 = np.zeros_like(v0)
    labels = np.arange(m)
    for k in range(r-1,-1,-1):
        X = levels[k][:,None]
        Y = cl[X | bits]
        diff = X ^ Y
        valid = (diff & -diff) == bits  # label is min(Y\X)
        idx = np.where(valid,pos[Y],len(levels[k+1]))
        down = v0[idx,labels]
        if k == 0:
            g = tuple(map(int,down.sum(axis=1)[0]))
            break
        up = v1[idx,labels]
        w = min(1+(r-k)//2,1+(r-1)//2)
        old = down.shape[-1]
        a = np.zeros((len(X)+1,m,w),dtype=np.int64)
        b = np.zeros_like(a)
        # Actual previous labels belong to X, so equality contributes nothing.
        np.cumsum(down,axis=1,out=b[:-1,:,:old])
        a[:] = b
        if w > 1:
            a[:-1,::-1,1:] += np.cumsum(up[:,::-1,:w-1],axis=1)
        v0,v1 = a,b
    top_sizes = sizes[rk == r]
    mu_abs = (-1)**r * int(np.sum(np.where(top_sizes%2, -1, 1)))
    assert g[0] == mu_abs and all(a > 0 for a in g) and len(g) == 1+(r-1)//2
    return r,len(flats),g

@lru_cache(None)
def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ).sqf_part()
    seq = p.sturm()
    def variations(vals):
        signs = [1 if v>0 else -1 for v in vals if v != 0]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (p.degree(),
            variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.eval(0) for f in seq]),
            variations([f.LC() for f in seq]))

def ladder(n):
    G = nx.cycle_graph(n)
    G.add_edges_from((i,i+n//2) for i in range(n//2))
    return G

def bridged10():
    G = nx.disjoint_union(nx.complete_graph(4),nx.complete_graph(4))
    for u,v,w in [(0,1,8),(4,5,9)]:
        G.remove_edge(u,v)
        G.add_edges_from([(u,w),(v,w)])
    G.add_edge(8,9)
    return G
'''
(work/"engine.py").write_text(source)
import sys, json
from collections import Counter
sys.path.insert(0,str(work))
from engine import *
print("Engine and results directory:",work,flush=True)

E4 = [(0,1),(0,3),(1,2),(2,3)]
assert gamma(4,E4,0) == (3,12,(3,5))  # U_{3,4}: H*=3+11x+3x^2
graphs = [
    ("Petersen",nx.petersen_graph()),
    ("pentagonal_prism",nx.circular_ladder_graph(5)),
    ("Mobius10",ladder(10)),
    ("bridged10",bridged10()),
    ("hexagonal_prism",nx.circular_ladder_graph(6)),
    ("Mobius12",ladder(12)),
]
start = time.monotonic()
for name,G in graphs:
    E,chords,reps = signed_edges_and_orbits(G)
    records = []
    hist = Counter()
    print(name,"switching/automorphism orbits:",len(reps),flush=True)
    for s,mult in reps:
        if time.monotonic()-start > 260:
            break
        neg = sum(1<<e for j,e in enumerate(chords) if s>>j&1)
        r,nf,g = gamma(len(G),E,neg)
        d,vm,vz,vp = sturm(g)
        hist[(r,d,vm,vz,vp)] += mult
        records.append((s,mult,r,nf,g,(d,vm,vz,vp)))
        if vm-vz != d:
            print("CANDIDATE",name,"signed edges",
                  [(u,v,-1 if neg>>i&1 else 1) for i,(u,v) in enumerate(E)],
                  "gamma ascending",g,"square-free Sturm",(d,vm,vz,vp),flush=True)
            break
    (work/(name+".json")).write_text(json.dumps(
        dict(edges=E,chords=chords,records=records)))
    print("completed orbits",len(records),"of",len(reps),
          "weighted (rank,sqf degree,V(-inf),V(0),V(+inf))",dict(hist),
          "first two (sign mask,weight,rank,flats,gamma,Sturm)",records[:2],
          "elapsed",round(time.monotonic()-start,2),flush=True)
    if len(records)<len(reps) or any(v[0] != v[1]-v[2] for *_,v in records):
        break
```
