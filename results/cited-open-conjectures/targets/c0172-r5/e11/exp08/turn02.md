```python
from pathlib import Path
import sys
sys.path.insert(0, str(Path.cwd()))
if not Path("longseam.py").is_file():
    Path("longseam.py").write_text(r'''
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
import numpy as np
L=(0,1,2,3,4)
R=(0,9,8,7,6)
T=frozenset((1,2,8,9))
chords=tuple((a,b) for a,b in combinations(range(5),2) if b>a+1)
def edge(a,b):
    return min(a,b),max(a,b)
@lru_cache(None)
def poly(p):
    if len(p)<3: return ((),)
    return tuple(((p[0],p[k],p[-1]),)+u+v for k in range(1,len(p)-1)
                 for u in poly(p[:k+1]) for v in poly(p[k:]))
def disks(interior):
    p=tuple(range(10))
    if not interior:
        yield from poly(p)
        return
    for n in range(3,11):
        for ns in combinations(p,n):
            arcs=[tuple(i%10 for i in range(a,b+1))
                  for a,b in zip(ns,ns[1:]+(ns[0]+10,))]
            star=tuple((10,a[0],a[-1]) for a in arcs)
            for fs in product(*(poly(a) for a in arcs)):
                yield star+sum(fs,())
def sectors(interior):
    for f in disks(interior):
        E=frozenset(edge(i,j) for tri in f for i,j in combinations(tri,2))
        fw={(1,7),(2,7)}<=E
        bw={(3,8),(3,9)}<=E
        cross=any((i,j) in E for i in (1,2) for j in (8,9))
        if not (cross or ((fw or bw) and not interior)): continue
        def mask(s):
            return sum(1<<k for k,(a,b) in enumerate(chords) if edge(s[a],s[b]) in E)
        marks=tuple(t for t in f if T.isdisjoint(t))
        yield f,E,marks,mask(L),mask(R),fw,bw,cross
def triples(cnt):
    A=np.zeros((64,64),dtype=object)
    for (a,b),v in cnt.items(): A[a,b]=v
    C=np.array([[int(not(a&b)) for b in range(64)] for a in range(64)],dtype=object)
    D=A@C
    return sum((D@D@D).diagonal())
''')
from longseam import *
import shutil
print("compiler",shutil.which("g++") or shutil.which("clang++"),flush=True)
tables={}
for n in (0,1):
    for f,E,m,l,r,fw,bw,c in sectors(n):
        for label,yes in (("helper",not n and (fw or bw)),("cross",c),("union",True)):
            if not yes: continue
            a,b,u,v=tables.setdefault((label,n),[Counter(),Counter(),Counter(),Counter()])
            a[l,r]+=1; b[l,r]+=2**len(m)
            u[len(m)]+=1; v[int(not(l&r))]+=1
for (label,n),(a,b,u,v) in tables.items():
    print(label,n,"cores",sum(a.values()),"mark histogram",sorted(u.items()),
          "admissible repeated cores",v[1],"ordered triples (core,marked)",triples(a),triples(b),flush=True)
for label in ("cross","union"):
    x=tables[label,0]; y=tables[label,1]
    print(label,"mixed 0/1 interior: ordered triples (core,marked)",
          triples(x[0]+y[0]),triples(x[1]+y[1]),flush=True)

Path("seamjoin.py").write_text(r'''
from longseam import *
from pysat.solvers import Solver
def mp(i):
    j=(i+1)%3
    return (0,1+4*i,2+4*i,3+4*i,4+4*i,13+i,4+4*j,3+4*j,2+4*j,1+4*j,16+i)
def universal(ss,selection=None):
    nb={}; tri=[]; selected=[]
    for i,(f,E,m,*_) in enumerate(ss):
        p=mp(i)
        for a,b in E:
            nb.setdefault(p[a],set()).add(p[b]); nb.setdefault(p[b],set()).add(p[a])
        for k,t in enumerate(m):
            if selection is None or selection[i]>>k&1:
                u=tuple(p[a] for a in t); tri.append(u)
                if selection is not None: selected.append(u)
    for i,t in enumerate(selected,19):
        nb[i]=set(t)
        for a in t: nb[a].add(i)
    def lit(a,c): return 1+4*a+c
    with Solver(name='g3') as S:
        S.add_clause([lit(0,0)])
        for v,N in nb.items():
            S.add_clause([lit(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): S.add_clause([-lit(v,a),-lit(v,b)])
            for bad in combinations(range(4),min(3,len(N))-1):
                S.add_clause([lit(w,c) for w in N for c in range(4) if c not in bad])
        for t in tri:
            for a,b in combinations(t,2):
                for c in range(4): S.add_clause([-lit(a,c),-lit(b,c)])
        if not S.solve(): return None
        M=set(S.get_model())
    col={a:next(c for c in range(4) if lit(a,c) in M) for a in nb}
    assert all(len({col[w] for w in N})>=min(len(N),3) for N in nb.values())
    assert all(len({col[w] for w in t})==3 for t in tri)
    return col
''')
from seamjoin import universal
cnt=Counter(); fails=[]
for s in sectors(0):
    if s[3]&s[4]: continue
    w=universal([s]*3)
    for label,yes in (("helper",s[5] or s[6]),("cross",s[7]),("union",True)):
        if yes: cnt[label,w is not None]+=1
    if w is None: fails.append(s)
print("repeated polygon, all mark subsets via one core coloring:",sorted(cnt.items()))
if fails: print("first universal-witness failure (not UNSAT for a graph):",fails[0][0])
````
