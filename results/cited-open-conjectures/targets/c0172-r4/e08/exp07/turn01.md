```python
import tempfile
from pathlib import Path
work = Path(tempfile.mkdtemp(prefix="slit14_"))
src = r'''
import itertools as it
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import numpy as np

g6 = b"QhfBKWFAWD`B?bA@b?GCFK_Nw??"
L = nx.from_graph6_bytes(g6)
ok, emb = nx.check_planarity(L)
assert ok and len(L)==18
seen = set()
oriented = []
for a in emb:
    for b in emb[a]:
        if (a,b) not in seen:
            f = tuple(emb.traverse_face(a,b,seen))
            assert len(f)==3
            oriented.append(f)
F = tuple(sorted(tuple(sorted(f)) for f in oriented))
assert len(F)==len(set(F))==32
def edges(f): return it.combinations(sorted(f),2)
def disk(fs):
    fs = tuple(sorted(tuple(sorted(f)) for f in fs))
    e = Counter(e for f in fs for e in edges(f))
    assert set(e.values()) <= {1,2}
    g = nx.Graph()
    g.add_edges_from(e)
    r = nx.Graph()
    r.add_edges_from(a for a,k in e.items() if k==1)
    assert nx.is_connected(g) and nx.is_connected(r) and set(dict(r.degree()).values())=={2}
    assert len(g)-len(e)+len(fs)==1
    return g, frozenset(r), fs

dual = {i: sorted(j for j in range(len(F)) if len(set(F[i])&set(F[j]))==2) for i in range(len(F))}
autos = list(nx.isomorphism.GraphMatcher(L,L).isomorphisms_iter())
fautos = [tuple(F.index(tuple(sorted(m[x] for x in f))) for f in F) for m in autos]
def strip_reps(k):
    def grow(p,vs):
        if len(p)==k:
            if p==min(min(t,t[::-1]) for m in fautos for t in [tuple(m[i] for i in p)]):
                yield p
            return
        for j in dual[p[-1]]:
            if len(set(F[j])-vs)==1:
                yield from grow(p+(j,),vs|set(F[j]))
    for i,f in enumerate(F):
        yield from grow((i,),set(f))

def constraints(g,fs,mark):
    marked = set(mark)
    assert marked <= set(fs)
    touched = {v for f in marked for v in f}
    H = set(marked)
    P = set()
    for v in set(g)-touched:
        nb = tuple(sorted(g[v]))
        if len(nb)>=3: H.add(nb)
        if len(nb)==2: P.add(nb)
    return tuple(sorted(H)),tuple(sorted(P))

@lru_cache(maxsize=12)
def indices(n):
    return np.arange(1<<(n-1),dtype=np.uint32)

def xor_term(vertices,H,J):
    # Equate color variables, not graph vertices' neighborhoods.
    par = {v:v for v in vertices}
    def root(v):
        while v!=par[v]: v=par[v]
        return v
    for a,b in J: par[root(a)]=root(b)
    roots = sorted({root(v) for v in vertices})
    pos = {v:roots.index(root(v)) for v in vertices}
    masks = set()
    for h in H:
        m = sum(1<<i for i in {pos[v] for v in h})
        if m.bit_count()<3: return 0
        masks.add(m)
    minimal = []
    for m in sorted(masks,key=int.bit_count):
        if not any((s&m)==s for s in minimal): minimal.append(m)
    n=len(roots)
    I=indices(n)
    good=np.ones(len(I),dtype=np.bool_)
    for m in minimal:
        t=I&m
        good &= (t!=0)&(t!=m)
    w=good.astype(np.int32)
    b=1
    while b<len(w):
        t=w.reshape(-1,2*b)
        x,y=t[:,:b],t[:,b:]
        d=x-y
        x+=y
        y[:]=d
        b*=2
    if n<=21:
        total=int((w.astype(np.int64)**3).sum())
    else:
        vals,nums=np.unique(w,return_counts=True)
        total=sum(int(v)**3*int(k) for v,k in zip(vals,nums))
    q,r=divmod(total,len(w))
    assert r==0 and q>=0
    return q

def count(g,fs,mark,detail=False):
    H,P=constraints(g,fs,mark)
    terms=[((-1)**k,J,xor_term(tuple(g),H,J)) for k in range(len(P)+1) for J in it.combinations(P,k)]
    c=sum(s*v for s,J,v in terms)
    assert c>=0 and c%6==0 if H else c>=0
    return (c,terms) if detail else c
def maximal(fs,U):
    U=set(U)
    return tuple(f for f in fs if U.isdisjoint(f))
'''
(work/"slit.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from slit import *
print("WORK",str(work),"automorphisms",len(autos),flush=True)
# Reproduce the pinned normalization on the specified vertex deletion first.
g,r,fs=disk(f for f in F if 4 not in f)
baseline=count(g,fs,())
assert baseline==52232304, baseline
print("L-4 unmarked pinned",baseline,flush=True)
for k in range(2,7):
    nrep=0
    hist=Counter()
    ranges={}
    earbest=None
    for p in strip_reps(k):
        nrep+=1
        g,r,fs=disk(f for i,f in enumerate(F) if i not in p)
        assert set(g)==set(L)
        ears={v for v in g if len(g[v])==2}
        hist[len(ears)]+=1
        cases={"bare":(), "protect rim":maximal(fs,r),
               "protect degree <=3":maximal(fs,[v for v in g if len(g[v])<=3])}
        cache={}
        for name,marks in cases.items():
            if marks not in cache: cache[marks]=count(g,fs,marks)
            c=cache[marks]
            if name not in ranges: ranges[name]=[c,c]
            ranges[name]=[min(c,ranges[name][0]),max(c,ranges[name][1])]
            if ears and (earbest is None or c<earbest[0]):
                earbest=(c,tuple(F[i] for i in p),name,sorted(ears),len(marks),count(g,fs,marks,True)[1])
    print("strip faces",k,"orbits",nrep,"ear histogram",dict(hist),"pinned core ranges",ranges,
          "lowest with ear",earbest,flush=True)
```
