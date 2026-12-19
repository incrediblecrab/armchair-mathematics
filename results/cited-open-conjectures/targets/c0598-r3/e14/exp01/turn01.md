```python
import tempfile, pathlib
work = pathlib.Path(tempfile.mkdtemp(prefix="two_guard_", dir="."))
src = r'''
import itertools as it
from collections import Counter
from functools import lru_cache
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def adj(G):
    v = sorted(G)
    return tuple(sum(1 << j for j,y in enumerate(v) if G.has_edge(x,y)) for x in v)

def p6(A):
    def extend(path, avail):
        if len(path) == 6:
            return path
        last = path[-1]
        for j in bits(avail & A[last]):
            q = extend(path+(j,), avail & ~A[last] & ~(1<<j))
            if q:
                return q
    for i in range(len(A)):
        q = extend((i,), ((1<<len(A))-1) ^ (1<<i))
        if q:
            return q

def attach(A, mask):
    n = len(A)
    return tuple(a | (((mask>>i)&1)<<n) for i,a in enumerate(A)) + (mask,)

@lru_cache(None)
def evasion(A,k):
    n = len(A)
    N = [a | (1<<i) for i,a in enumerate(A)]
    expand = [0]*(1<<n)
    for m in range(1,1<<n):
        b = m & -m
        expand[m] = expand[m^b] | N[b.bit_length()-1]
    places = list(it.combinations_with_replacement(range(n),k))
    ids = {c:i for i,c in enumerate(places)}
    moves = [set(ids[tuple(sorted(t))] for t in it.product(*(bits(N[x]) for x in c))) for c in places]
    S = [((1<<n)-1) & ~expand[sum(1<<x for x in set(c))] for c in places]
    while True:
        T = S.copy()
        for i,ds in enumerate(moves):
            for j in ds:
                T[i] &= expand[S[j]]
        if T == S:
            return all(T)
        S = T

def cores():
    atlas = nx.graph_atlas_g()
    ids = {}
    records = []
    counts = Counter()
    for i,G in enumerate(atlas):
        n = len(G)
        if n not in (6,7):
            continue
        counts[n,'all'] += 1
        if p6(adj(G)):
            continue
        counts[n,'free'] += 1
        resistant = []
        for comp in nx.connected_components(G):
            H = G.subgraph(comp)
            A = adj(H)
            if evasion(A,1):
                assert not evasion(A,2)
                resistant.append(H)
        if not resistant:
            continue
        assert len(resistant) == 1
        Q = resistant[0]
        key = (len(Q),Q.number_of_edges(),tuple(sorted(dict(Q.degree()).values())))
        if key not in ids:
            ids[key] = [(j,H) for j,H in enumerate(atlas) if len(H)==key[0] and H.number_of_edges()==key[1] and tuple(sorted(dict(H.degree()).values()))==key[2]]
        j = next(j for j,H in ids[key] if nx.is_isomorphic(Q,H))
        records.append((i,n,j))
        counts[n,'retained'] += 1
        counts[n,'disconnected'] += int(len(Q)<n)
    return atlas,records,counts

@lru_cache(None)
def rows(A):
    # One boundary vertex x and its guard g; g is anticomplete to Q.
    return tuple(m for m in range(1,1<<len(A)) if not p6(attach(attach(A,m),1<<len(A))))
'''
(work/"base.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from base import *
atlas,records,counts = cores()
print("workspace",work)
for n in (6,7):
    js = sorted({j for _,w,j in records if w==n})
    print("W order",n,{k:counts[n,k] for k in ('all','free','retained','disconnected')},
          "distinct resistant components",len(js))
    print("admissible nonempty boundary row counts: min,max",
          min(len(rows(adj(atlas[j]))) for j in js),max(len(rows(adj(atlas[j]))) for j in js))
print("distinct Q across both orders",len({j for _,_,j in records}))
```
