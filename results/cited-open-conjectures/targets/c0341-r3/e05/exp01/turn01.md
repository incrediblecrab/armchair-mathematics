```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations, product
from collections import Counter
import runpy

work = Path(mkdtemp(prefix="ico_split_", dir="."))
module = work / "experiment.py"
module.write_text('''
import networkx as nx
import numpy as np
from itertools import combinations
from functools import lru_cache

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L0 = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
inc = {2,5,6,12,14,15,17,24,29}
L = tuple(x + 2*(i in inc) for i,x in enumerate(L0))
H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
V = tuple(v for v in range(12) if v not in (0,3))
# Each triangular face at v specifies a consecutive pair in its rotation.
pairs = {v: tuple((a,b) for a,b in combinations(sorted(G[v]),2)
                  if G.has_edge(a,b)) for v in V}
assert all(len(p)==5 for p in pairs.values())
assert nx.check_planarity(G)[0]

def paths(vertices=(), choices=(), lengths=()):
    assert len(vertices)==len(choices)==len(lengths)
    moves = {(v,w): 12+j for j,(v,c) in enumerate(zip(vertices,choices))
             for w in pairs[v][c]}
    P = [(moves.get((u,v),u), moves.get((v,u),v), L[i], int(i in H))
         for i,(u,v) in enumerate(E)]
    P += [(v,12+j,d,1) for j,(v,d) in enumerate(zip(vertices,lengths))]
    return P

def oddg(P,n):
    # Shortest distance from (v,0) to (v,1) in the parity double cover.
    d = np.full((2*n,2*n), 10000, dtype=np.int32)
    np.fill_diagonal(d,0)
    for u,v,l,_ in P:
        for p in (0,1):
            a,b = 2*u+p, 2*v+(p^(l&1))
            d[a,b] = d[b,a] = min(d[a,b],l)
    for j in range(2*n):
        np.minimum(d,d[:,j,None]+d[j,None,:],out=d)
    return int(np.diag(d[::2,1::2]).min())

@lru_cache(None)
def tables(n):
    m = np.arange(1<<n,dtype=np.int32)
    bit = np.array([(m>>u)&1 for u in range(n)],dtype=np.int16)
    both = {(u,v):bit[u]*bit[v] for u in range(n) for v in range(u+1,n)}
    either = {(u,v):bit[u]|bit[v] for u in range(n) for v in range(u+1,n)}
    terminal = bit[[v for v in range(n) if v not in (0,3)]].sum(axis=0,dtype=np.int16)
    return terminal,both,either

def independence(P,n):
    terminal,both,either = tables(n)
    score = terminal.copy()
    W = n-2
    for u,v,l,h in P:
        e = (min(u,v), max(u,v))
        if l==1:
            score -= 100*both[e]  # larger than all positive weight combined
        elif h:
            W += l-1
            score += l//2
            score -= both[e] if l%2 else either[e]
    m = int(score.argmax())
    return W,int(score[m]),m
''', encoding="ascii")
x = runpy.run_path(str(module))
paths, oddg, independence = (x[t] for t in ("paths","oddg","independence"))
print("Reusable module:",module,flush=True)
base = paths()
print("Unsplit (odd girth,W,A,mask):",oddg(base,12),*independence(base,12))
assert (oddg(base,12), *independence(base,12)[:2]) == (9,30,13)

hist = Counter()
best = None
winners = []
for vs in combinations(x["V"],2):
    for cs in product(range(5), repeat=2):
        P = paths(vs,cs,(5,5))
        g = oddg(P,14)
        if g < 9:
            hist[g,None] += 1
            continue
        W,A,m = independence(P,14)
        assert W == 40
        hist[g,A] += 1
        row = (A,vs,cs,m)
        if best is None or row < best:
            best = row
        if 3*W > 7*A:
            winners.append(row)
assert sum(hist.values()) == 1125
print("Counts (odd girth,A):", sorted(hist.items(),key=str))
print("Best eligible (A,split vertices,lex pair indices,attaining terminal mask):",best)
print("Strict winners:",len(winners),winners[:4])
```
