```python
import itertools as I, shutil, importlib.util, ctypes.util
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

print("libraries:", {p:bool(importlib.util.find_spec(p)) for p in ("pynauty","igraph","rdkit","rustworkx","numba")},flush=True)
print("system:", {p:ctypes.util.find_library(p) for p in ("nauty","bliss","igraph")},flush=True)

def canon(w):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in w)
S=[w for w in I.product(range(4),repeat=4) if w[0]!=w[1] and w[2]!=w[3]]
idx={w:i for i,w in enumerate(S)}
oi={}
O=np.array([[oi.setdefault(canon(s+t),len(oi)) for t in S] for s in S],np.int16)
W=list(oi)
def enc(B): return int.from_bytes(np.packbits(B,bitorder="little").tobytes(),"little")
def dec(x): return np.unpackbits(np.frombuffer(x.to_bytes(109,"little"),np.uint8),bitorder="little")[:868]
diag=enc(np.isin(np.arange(868),np.diag(O)))
reps=sorted({idx[canon(s)] for s in S})
rr=[reps.index(idx[w[:4]]) for w in W]
cc=[idx[w[4:]] for w in W]
def prod(a,b):
    C=dec(a)[O[reps]] @ dec(b)[O]
    return enc(C[rr,cc]!=0)
def ends(w):
    return (w[1],w[3],w[4],w[6]),(w[0],w[2],w[5],w[7])
def word(p,e):
    return (e[0],p[0],e[1],p[1],p[2],e[2],p[3],e[3])
pi=list(I.permutations(range(4)))
back=[]
for f in pi:
    ids=[]
    for w in W:
        p,e=ends(w)
        ids.append(oi[canon(word(tuple(p[i] for i in f),tuple(e[i] for i in f)))])
    back.append(np.argsort(ids))
def shore(g):
    ports=sorted(v for v in g if g.degree(v)==2)
    B=np.zeros(868,np.uint8)
    for C in I.product(range(4),repeat=len(g)):
        if C!=canon(C) or any(C[u]==C[v] for u,v in g.edges): continue
        if any(len({C[u] for u in g[v]})!=2 for v in g if v not in ports): continue
        P=tuple(C[v] for v in ports)
        choices=[[e for e in range(4) if e!=C[v] and len({C[u] for u in g[v]}|{e})==2] for v in ports]
        for E in I.product(*choices): B[oi[canon(word(P,E))]]=1
    return B
def ring(pieces):
    G=nx.Graph()
    groups=[]
    for g,f in pieces:
        off=len(G); G.add_edges_from((u+off,v+off) for u,v in g.edges)
        ports=sorted(v for v in g if g.degree(v)==2)
        groups.append([off+ports[j] for j in f])
    for i,grp in enumerate(groups): G.add_edges_from(zip(grp[2:],groups[(i+1)%len(groups)][:2]))
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    return G
def direct(G,q):
    def var(v,c): return 1+v*q+c
    with Solver(name='g3') as sol:
        for v in G:
            sol.add_clause([var(v,c) for c in range(q)])
            for a,b in I.combinations(range(q),2): sol.add_clause([-var(v,a),-var(v,b)])
        for u,v in G.edges:
            for c in range(q): sol.add_clause([-var(u,c),-var(v,c)])
        for v in G:
            a,b,c=G[v]
            for t in range(q): sol.add_clause([-var(a,t),-var(b,t),-var(c,t)])
            for x,y,z in I.permutations(range(q),3): sol.add_clause([-var(a,x),-var(b,y),-var(c,z)])
        if not sol.solve(): return None
        m=set(sol.get_model())
        ans=tuple(next(i for i in range(q) if var(v,i) in m) for v in range(len(G)))
        assert all(ans[u]!=ans[v] for u,v in G.edges) and all(len({ans[u] for u in G[v]})==2 for v in G)
        return ans
atlas=[g for g in nx.graph_atlas_g() if len(g)>=4 and nx.is_connected(g) and sorted(dict(g.degree()).values())==[2]*4+[3]*(len(g)-4)]
rel={}
for g in atlas:
    b=shore(g)
    print("seed",nx.to_graph6_bytes(g,header=False).strip(),int(b.sum()))
    for f,row in zip(pi,b[back]): rel.setdefault(enc(row),(g,f))
A=list(rel)
print("diag reps",diag.bit_count(),"oriented counts",dict(Counter(x.bit_count() for x in A)),flush=True)
neg=[]
for a,b in I.product(A,repeat=2):
    ab=prod(a,b)
    ok=bool(ab&diag)
    ref=np.any(np.logical_and(dec(a)[O],dec(b)[O].T))
    assert ok==ref,(ok,ref,(ab&diag).bit_count())
    if not ok: neg.append((a,b))
print("exact zero pairs",len(neg),flush=True)
if neg:
    a,b=neg[0]
    G=ring([rel[a],rel[b]])
    print("first zero",[(nx.to_graph6_bytes(g,header=False).strip(),f) for g,f in (rel[a],rel[b])],
          nx.to_graph6_bytes(G,header=False).strip(),direct(G,4),direct(G,len(G)),flush=True)
else:
    G=ring([rel[A[0]],rel[A[1]]]); print("positive crosscheck",direct(G,4),flush=True)

def minimal(arr):
    out=[]
    for x in sorted(set(arr),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in out): out.append(x)
    return out
M=minimal(A)
T=[enc(dec(a)[[oi[canon(w[4:]+w[:4])] for w in W]]) for a in M]
P={prod(a,b) for a,b in I.product(M,repeat=2)}
print("distinct pair products",len(P),"minimal pair products",len(minimal(P)),
      "distinct pair products with some zero-diagonal triple",sum(any(not (p&t) for t in T) for p in P),flush=True)
# For a positive all-length certificate only: if a superset has a zero
# diagonal, its subset does too. No such pruning is used to infer feasibility.
F=minimal(P); reached=minimal(P); level=2
while F and level<9:
    products={prod(x,a) for x in F for a in M}
    novel=minimal(x for x in products if not any((y&x)==y for y in reached))
    print("length",level+1,"products",len(products),"zero diag",sum(not bool(x&diag) for x in products),
          "novel minimal",len(novel),flush=True)
    reached=minimal(reached+novel); F=[x for x in novel if x in reached]; level+=1
```
