```python
import itertools
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

R=(1,1,2,3)
def split_edge(G,u,v,x):
    assert G.has_edge(u,v) and x not in G
    G.remove_edge(u,v)
    G.add_edges_from(((u,x),(x,v)))

# Rebuild the logged fragment with fixed labels, without assuming its profiles.
F=nx.from_graph6_bytes(b"KIOgcUC_`_?F")
J=nx.from_graph6_bytes(b"KJ?kcS?QK@?d")
assert len(F)==len(J)==12
split_edge(F,0,9,12)
split_edge(F,1,2,13)
split_edge(J,4,7,12)
F=nx.compose(F,nx.relabel_nodes(J,{v:14+v for v in J}))
F.add_edge(13,26)
r=12
assert set(F)==set(range(27)) and nx.is_connected(F)
assert all(d==(2 if v==r else 3) for v,d in F.degree())

def check(G,col):
    assert set(G)==set(col)
    for u in G:
        for v in nx.single_source_shortest_path_length(G,u,cutoff=R[col[u]]):
            assert u==v or col[u]!=col[v],(u,v,col[u])
def var(v,c):
    return 4*v+c+1
def word(col):
    return ''.join("ABCD"[col[v]] for v in sorted(col))
cnf=[]
dist=dict(nx.all_pairs_shortest_path_length(F))
for u in sorted(F):
    q=[var(u,c) for c in range(4)]
    cnf.append(q)
    cnf.extend([-a,-b] for a,b in itertools.combinations(q,2))
    for v in sorted(F):
        if v>u:
            cnf.extend([-var(u,c),-var(v,c)] for c in range(4) if dist[u][v]<=R[c])
profiles={}
for p in itertools.product(*(range(s+1) for s in R)):
    extra=[]
    for c,h in enumerate(p):
        extra.extend([-var(v,c)] for v in F if dist[r][v]<h)
        if h<R[c]:
            extra.append([var(v,c) for v in F if dist[r][v]==h])
    with Solver(name='g4',bootstrap_with=cnf+extra) as sat:
        if not sat.solve(): continue
        model=sat.get_model()
        col={v:next(c for c in range(4) if model[var(v,c)-1]>0) for v in F}
        check(F,col)
        assert tuple(min([s]+[dist[r][v] for v in F if col[v]==c]) for c,s in enumerate(R))==p
        profiles[''.join(map(str,p))]=col
print("exact root profiles:",sorted(profiles))
for p in ('1103','0121','1021'):
    print("fragment witness",p,word(profiles[p]))

# Use a residual-syndrome witness with three simultaneous attachments.
G=nx.from_graph6_bytes(b'O?BC`COSHOP@P?A?cG?@B')
S=[(6,7),(1,9),(4,13)]
for i,(u,v) in enumerate(S):
    split_edge(G,u,v,16+i)
col={i:"ABCD".index(c) for i,c in enumerate('ABDABDBABCACABBACAA')}
check(G,col)
used=[]
for i,(u,v) in enumerate(S):
    x=16+i
    local={col[t] for t in (u,v,x)}
    assert not {2,3}<=local
    p='1103' if 2 not in local else ('1021' if col[x]==0 else '0121')
    off=19+27*i
    G=nx.compose(G,nx.relabel_nodes(F,{v:off+v for v in F}))
    G.add_edge(x,off+r)
    col.update({off+v:c for v,c in profiles[p].items()})
    used.append(p)
assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
check(G,col)
print("expanded order, size, profiles, full witness:",len(G),G.number_of_edges(),used,word(col))
print("choices at 14 and 16:",480*2**21,3874*2**24,
      "total:",480*2**21+3874*2**24,"residual choices:",5*2**15)
```
