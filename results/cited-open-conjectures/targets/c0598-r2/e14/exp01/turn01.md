```python
import itertools as it
import os, tempfile, shutil
import networkx as nx
from collections import Counter
from pathlib import Path

wd = Path(tempfile.mkdtemp(prefix="seven_core_", dir="."))
lib = r'''
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def haspath(adj, length=6):
    V = (1 << len(adj))-1
    def ext(x, free, left):
        if left == 1: return True
        return any(ext(y, free & ~adj[x] & ~(1<<y), left-1)
                   for y in bits(free & adj[x]))
    return any(ext(x, V ^ (1<<x), length) for x in range(len(adj)))

def components(adj):
    unseen = (1<<len(adj))-1
    while unseen:
        s = unseen & -unseen
        todo = s
        while todo:
            b = todo & -todo
            todo ^= b
            a = adj[b.bit_length()-1] & unseen & ~s
            s |= a
            todo |= a
        unseen ^= s
        yield s

def dismantles(adj,s):
    while s & (s-1):
        for x in bits(s):
            if any(not (adj[x] & s & ~((1<<y)|adj[y]))
                   for y in bits(adj[x]&s)):
                s ^= 1<<x
                break
        else: return False
    return True

def extend(adj,t):
    n=len(adj)
    return [a | (((t>>i)&1)<<n) for i,a in enumerate(adj)]+[t]

def guardwin(adj,Q):
    # One mobile cop on adj; robber confined to Q by two stationary roots.
    N=[t|1<<i for i,t in enumerate(adj)]
    w=[Q & ~t for t in N]
    while all(w):
        p=[sum(1<<r for r in bits(Q) if N[r]&v) for v in w]
        z=w.copy()
        for i in range(len(N)):
            for j in bits(N[i]):
                z[i] &= p[j]
        if z==w: return False
        w=z
    return True
'''
(wd/"common.py").write_text(lib)
exec(lib)
atlas=nx.graph_atlas_g()
counts=Counter()
data=[]
for G in atlas:
    if len(G)!=7: continue
    counts['all']+=1
    K=[sum(1<<v for v in G[u]) for u in range(7)]
    if haspath(K): continue
    counts['p6free']+=1
    hard=[s for s in components(K) if not dismantles(K,s)]
    if not hard: continue
    Q,=hard
    counts['hard']+=1
    ts=[]
    for t in range(127):
        L=extend(K,t)
        if haspath(extend(L,128)): continue
        if guardwin(L,Q): continue
        ts.append(t)
    # Both rooted halves are connected, so each component must be reached.
    if any(not any(t&s for t in ts) for s in components(K)): continue
    counts['reachable']+=1
    data.append((K,Q,ts))
import json
(wd/"cores.json").write_text(json.dumps(data))
print("directory",str(wd),"compilers",[(s,shutil.which(s)) for s in ('c++','g++','clang++')])
print(counts)
print("remaining by component size",Counter(q.bit_count() for k,q,t in data))
print("catalogue sizes incl empty",sorted(Counter(len(t) for k,q,t in data).items()))
print("C6-containing cores",sum(any(all((K[i]&s).bit_count()==2 for i in bits(s)) and nx.is_connected(nx.Graph([(i,j) for i in bits(s) for j in bits(s & K[i])])) for s in [127^(1<<j) for j in range(7)]) for K,q,t in data))
```
