```python
import os, tempfile, importlib.util, shutil
from ctypes.util import find_library
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="starfill-", dir=".")).resolve()
print("workspace", work, flush=True)
print("optional tools", {x: shutil.which(x) for x in ("g++","gcc","cc","geng","plantri")},
      {x: bool(importlib.util.find_spec(x)) for x in ("igraph","pynauty","rdkit")},
      {x: find_library(x) for x in ("nauty","bliss","igraph")}, flush=True)

src = r'''
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

def edge(u,v):
    return (u,v) if u<v else (v,u)

@lru_cache(None)
def disks(k,t):
    # Extra edges only. The root edge is (0,k-1); internal labels start at k.
    if k==2:
        return ((),) if t==0 else ()
    out=[]
    for j in range(1,k-1):
        for s in range(t+1):
            a=j+1
            b=k-j
            A=tuple(range(a))+tuple(range(k,k+s))
            B=tuple(range(j,k))+tuple(range(k+s,k+t))
            split=([(0,j)] if j>1 else [])+([(j,k-1)] if j<k-2 else [])
            for da in disks(a,s):
                ea=[edge(A[u],A[v]) for u,v in da]
                for db in disks(b,t-s):
                    out.append(tuple(sorted(split+ea+[edge(B[u],B[v]) for u,v in db])))
    if t:
        for d in disks(k+1,t-1):
            if (0,k-1) not in d:
                out.append(tuple(sorted(d+((0,k),(k-1,k)))))
    assert len(set(out))==len(out)
    assert all(len(d)==k-3+3*t for d in out)
    return tuple(out)

@lru_cache(None)
def orbitwords(n):
    w=np.zeros((1,1),np.uint8)
    for i in range(1,n):
        m=np.maximum.reduce(w,axis=1)
        w=np.concatenate([np.column_stack((w[m+1>=c],np.full(np.count_nonzero(m+1>=c),c,np.uint8)))
                          for c in range(4)])
    return w

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

class Universe:
    # Each bit represents ONE full coloring orbit, shared by every cap table.
    # This keeps the tuple of contributions at its corners correlated, including
    # every alignment of colors not already used on the boundary.
    def __init__(self,n):
        self.w=w=orbitwords(n)
        self.all=(1<<len(w))-1
        self.one=[[packed(w[:,v]==c) for c in range(4)] for v in range(n)]
        self.pair=[[a[i]|a[j] for i,j in combinations(range(4),2)] for a in self.one]
        self.cache={}
    def star(self,mask):
        if mask not in self.cache:
            ids=[j for j in range(len(self.one)) if mask>>j&1]
            bad=0
            if len(ids)>=2:
                p=self.one if len(ids)==2 else self.pair
                for c in range(len(p[0])):
                    x=self.all
                    for j in ids:
                        x &= p[j][c]
                    bad |= x
            self.cache[mask]=self.all ^ bad
        return self.cache[mask]

def marks(g):
    n=len(g)
    u=Universe(n)
    ok=[u.star(sum(1<<j for j in g[v])) for v in range(n)]
    high=[v for v in range(n) if g.degree(v)>=4]
    base=u.all
    for v in range(n):
        if v not in high: base &= ok[v]
    def possible(t):
        x=base
        for v in t: x &= ok[v]
        return bool(x)
    return [t for k in (2,3) for t in combinations(high,k) if
            not possible(t) and all(possible(t[:i]+t[i+1:]) for i in range(k))]

def cycle(f):
    return min(s[i:]+s[:i] for s in (f,f[::-1]) for i in range(len(f)))

def places(g):
    ro=[]
    for v in range(len(g)):
        ns=sorted(g[v])
        ro.append([(ns[0],)+p for p in permutations(ns[1:])])
    first=next((v for v in range(len(g)) if len(ro[v])>1),None)
    if first is not None:
        ro[first]=[r for r in ro[first] if r[1]<r[-1]]
    out=set()
    for rot in product(*ro):
        nxt={(u,v):(v,r[(j+1)%len(r)]) for v,r in enumerate(rot) for j,u in enumerate(r)}
        fs=[]
        while nxt:
            start=d=next(iter(nxt))
            walk=[]
            while True:
                walk.append(d[0])
                d=nxt.pop(d)
                if d==start: break
            fs.append(tuple(walk))
        if len(fs)!=2-len(g)+g.number_of_edges(): continue
        for i,f in enumerate(fs):
            others=fs[:i]+fs[i+1:]
            if all(len(h)>=3 and len(set(h))==len(h) for h in others):
                out.add((cycle(f),tuple(sorted(map(cycle,others)))))
    return sorted(out)

def compositions(t,h):
    if not h:
        if not t: yield ()
    else:
        for s in range(t+1):
            for r in compositions(t-s,h-1): yield (s,)+r

def caprows(f,t,start,ncore,base,u):
    k=len(f)
    lab=f+tuple(range(start,start+t))
    for disk in disks(k,t):
        add=[0]*ncore
        inside=[0]*t
        chords=0
        for i,j in disk:
            a,b=lab[i],lab[j]
            if j<k:
                if base[a]>>b&1: break
                x,y=edge(a,b)
                chords |= 1<<(x*ncore+y)
            if i<k: add[a] |= 1<<b
            else: inside[i-k] |= 1<<b
            if j<k: add[b] |= 1<<a
            else: inside[j-k] |= 1<<a
        else:
            passed=u.all
            for mask in inside: passed &= u.star(mask)
            yield (chords,tuple(add),passed,tuple(edge(lab[i],lab[j]) for i,j in disk))

def sweep(g,maxextra):
    n=len(g)
    base=tuple(sum(1<<j for j in g[v]) for v in range(n))
    low=[v for v in range(n) if g.degree(v)<=3]
    ps=places(g)
    for t in range(maxextra+1):
        u=Universe(n+t)
        orig=u.all
        for v in low: orig &= u.star(base[v])
        legal=bothbad=needs=0
        best=None
        cached={}
        for outer,bounded in ps:
            holes=tuple(f for f in bounded if len(f)>3)
            for sizes in compositions(t,len(holes)):
                start=n
                tables=[]
                for f,s in zip(holes,sizes):
                    key=(f,s,start)
                    if key not in cached: cached[key]=list(caprows(f,s,start,n,base,u))
                    tables.append(cached[key])
                    start+=s
                for rows in product(*tables):
                    used=0
                    for chord,_,_,_ in rows:
                        if used & chord: break
                        used |= chord
                    else:
                        legal+=1
                        acc=u.all
                        nbr=list(base)
                        for _,add,intern,_ in rows:
                            acc &= intern
                            for v in range(n): nbr[v] |= add[v]
                        for m in nbr: acc &= u.star(m)
                        # All graphs here have a degree >=3 vertex, hence each
                        # passing orbit uses >=3 colors and has exactly 24 lifts.
                        count=24*acc.bit_count()
                        needs+=bool(acc) and not bool(acc&orig)
                        bothbad+=not bool(acc)
                        if best is None or count<best[0]:
                            ix=(acc&-acc).bit_length()-1
                            word=''.join(map(str,u.w[ix])) if acc else None
                            best=(count,outer,bounded,tuple(r[3] for r in rows),word)
        print("graph",nx.to_graph6_bytes(g,header=False).strip().decode(),"extra",t,
              "legal",legal,"empty",bothbad,"require-original-low-repair",needs,
              "minimum",best, flush=True)
'''
(work/"experiment.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from experiment import *
print("disk counts k=3..7; t=0..3",
      [[len(disks(k,t)) for t in range(4)] for k in range(3,8)],flush=True)
for code in (b"FxeHo",b"Ffwhg"):
    g=nx.from_graph6_bytes(code)
    print("regenerated markings",code,marks(g),flush=True)
    sweep(g,3)
```
