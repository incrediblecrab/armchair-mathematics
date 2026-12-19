```python
import itertools as it
from collections import Counter, defaultdict
from functools import cache
import networkx as nx
from pysat.solvers import Solver

# Seek a strict upper certificate for gluings. If for EACH quotient vertex
# v there is a (5:2)-coloring in which all its neighbors get the same pair,
# add a third color at v. Concatenating the n palettes gives (5n:2n+1).
# Test all Petersen boundary types, not only walks contained in a pentagon.
pairs = list(it.combinations(range(5), 2))
target = [[j for j,b in enumerate(pairs) if set(a).isdisjoint(b)] for a in pairs]
perms = [tuple(pairs.index(tuple(sorted((p[a],p[b])))) for a,b in pairs)
         for p in it.permutations(range(5))]
def walks(path):
    if len(path)==7:
        if path[0] in target[path[-1]]:
            yield tuple(path)
    else:
        for j in target[path[-1]]:
            yield from walks(path+[j])
words = sorted({min(tuple(p[j] for j in w) for p in perms)
                for w in walks([0])})
turns = {i for i,w in enumerate(words) if w[1]==w[-1]}
print("labeled oriented heptagon Petersen words modulo palette permutation, "
      "with a turn at marked vertex 0:",len(words),len(turns),flush=True)

def cycles(g,n):
    def dfs(p):
        if len(p)==n:
            if p[1]<p[-1] and p[0] in g[p[-1]]:
                yield p
        else:
            for v in g[p[-1]]:
                if v>p[0] and v not in p:
                    yield from dfs(p+(v,))
    return sorted(f for u in g for f in dfs((u,)))

blocks=[]
base=nx.cycle_graph(5)
known=((0,13),(2,16),(3,4),(5,6),(8,9))
for t,a in enumerate((0,2,5,8),1):
    x,y=base[a]
    n=len(base)
    base.remove_node(a)
    nx.add_path(base,(a,n,n+1,n+2))
    base.add_edges_from(it.product((x,y),(a,n+2)))
    ps=[{tuple(sorted((v,f[i-1]))) for i,v in enumerate(f)} for f in cycles(base,5)]
    hits=set()
    def hit(s):
        p=next((p for p in ps if p.isdisjoint(s)),None)
        if p is None:
            assert len(s)==t+1
            hits.add(tuple(sorted(s)))
        elif len(s)<=t:
            for e in p:
                hit(s|{e})
    hit(set())
    for F in sorted(hits,key=lambda f:(f!=known,f)):
        g=base.copy()
        for u,v in F:
            n=len(g)
            g.remove_edge(u,v)
            nx.add_path(g,(u,n,n+1,v))
        if not any(t==b[0] and nx.is_isomorphic(g,b[2]) for b in blocks):
            blocks.append((t,F,g,cycles(g,7)))

def X(v,c):
    return 1+10*v+c
def formula(g):
    cs=[]
    for v in g:
        cs.append([X(v,c) for c in range(10)])
        cs.extend([-X(v,c),-X(v,d)] for c,d in it.combinations(range(10),2))
    for u,v in g.edges:
        cs.extend([-X(u,c)]+[X(v,d) for d in target[c]] for c in range(10))
    return cs
@cache
def canonical(w):
    return min(tuple(p[c] for c in w) for p in perms)
wordno={w:i for i,w in enumerate(words)}
assert all(canonical(w)==w for w in words)
D=[tuple((s+h*j)%7 for j in range(7)) for s in range(7) for h in (1,-1)]
transform=[tuple(wordno[canonical(tuple(w[j] for j in p))] for w in words) for p in D]
def move(m,tr):
    return sum(1<<j for i,j in enumerate(tr) if m>>i&1)
def feasible(sol,g,f,w,marked):
    pins=[X(v,c) for v,c in zip(f,w)]
    if marked is not None:
        assert w[(marked+1)%7]==w[marked-1]
        pins.extend(X(v,w[marked-1]) for v in g[f[marked]])
    if not sol.solve(assumptions=pins):
        return False
    model=set(sol.get_model())
    m=[next(c for c in range(10) if X(v,c) in model) for v in range(len(g))]
    assert tuple(m[v] for v in f)==w and all(m[v] in target[m[u]] for u,v in g.edges)
    assert marked is None or len({m[v] for v in g[f[marked]]})==1
    return True

full=(1<<len(words))-1
turnmask=sum(1<<i for i in turns)
library={}
plainhist=Counter()
foldhist=Counter()
unmarked_fold=Counter()
for bi,(t,F,g,fs) in enumerate(blocks):
    anyfold=set()
    with Solver(name='g4',bootstrap_with=formula(g)) as sol:
        for fi,f in enumerate(fs):
            raw=sum(1<<i for i,w in enumerate(words) if feasible(sol,g,f,w,None))
            plainhist[raw.bit_count()]+=1
            for j in range(7):
                masks=sum(1<<i for i,w in enumerate(words)
                          if (raw>>i&1) and w[(j+1)%7]==w[j-1] and feasible(sol,g,f,w,j))
                if masks:
                    anyfold.add(f[j])
                for reflection in range(2):
                    tr=transform[2*j+reflection]
                    a,b=move(raw,tr),move(masks,tr)
                    assert b & ~turnmask==0
                    foldhist[b.bit_count()]+=1
                    library.setdefault((a,b),(bi,fi,j,reflection))
    unmarked_fold[t,len(g)-len(anyfold)]+=1
print("unmarked boundary: extendible types per rim; folded boundary: extendible "
      "types per oriented marked rim; block classes by (t, vertices never foldable):",
      dict(sorted(plainhist.items())),dict(sorted(foldhist.items())),
      dict(sorted(unmarked_fold.items())),flush=True)

U,V=full,turnmask
for a,b in library:
    U &= a
    V &= b
least=min((b&d).bit_count() for a,b in library for c,d in library)
print("oriented profiles, universally extendible ordinary / folded types, "
      "least common folded types for a two-block identified vertex:",
      len(library),U.bit_count(),V.bit_count(),least,flush=True)
print("universal folded types as sequences of color pairs:",
      [tuple(pairs[c] for c in w) for i,w in enumerate(words) if V>>i&1],flush=True)

# For an unshared vertex it is not enough merely to find a coloring folding
# that vertex: its boundary word must extend to the other block. Test that
# joint requirement too, including the case where not every word is universal.
missing=Counter()
checked=Counter()
for bi,(t,F,g,fs) in enumerate(blocks):
    with Solver(name='g4',bootstrap_with=formula(g)) as sol:
        foldvar={}
        for v in g:
            flag=10*len(g)+1+v
            first=next(iter(g[v]))
            for u in g[v]:
                if u!=first:
                    for c in range(10):
                        sol.add_clause([-flag,-X(first,c),X(u,c)])
            foldvar[v]=flag
        for f in fs:
            for v in set(g)-set(f):
                raw=0
                for i,w in enumerate(words):
                    if sol.solve(assumptions=[foldvar[v]]+[X(u,c) for u,c in zip(f,w)]):
                        raw|=1<<i
                        if raw&U:
                            break
                checked[t]+=1
                if not raw&U:
                    missing[t]+=sum(not (raw&a) for a,b in library)
print("unshared vertex/rim tests by t, failed opposite-side profile matches:",
      dict(checked),dict(missing),flush=True)
```
