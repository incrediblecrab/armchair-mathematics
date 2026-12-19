```python
from pathlib import Path
src = r'''
from functools import lru_cache
from itertools import combinations, product
from collections import Counter
import numpy as np

# Boundary order: h,x,y,z,b,d,B,Z,Y,X; capitals are on the next spoke.
L=(0,1,2,3,4)
R=(0,9,8,7,6)
T=frozenset((1,2,8,9))
chords=tuple((a,b) for a,b in combinations(range(5),2) if b>a+1)
def edge(a,b):
    return (min(a,b),max(a,b))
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
'''
Path("longseam.py").write_text(src)
from longseam import *
import shutil
print("C++ compiler:",shutil.which("g++") or shutil.which("clang++"))
tables={}
for n in (0,1):
    for f,E,m,l,r,fw,bw,c in sectors(n):
        for label,yes in (("helper",not n and (fw or bw)),("cross",c),("union",True)):
            if not yes: continue
            k=label,n
            if k not in tables: tables[k]=[Counter(),Counter(),Counter(),Counter()]
            a,b,u,v=tables[k]
            a[l,r]+=1; b[l,r]+=2**len(m)
            u[len(m)]+=1; v[int(not(l&r))]+=1
for (label,n),(a,b,u,v) in tables.items():
    print(label,n,"cores",sum(a.values()),"mark histogram",sorted(u.items()),
          "admissible repeated cores",v[1],"ordered triples (core,marked)",triples(a),triples(b))
for label in ("cross","union"):
    x=tables[label,0]; y=tables[label,1]
    print(label,"mixed 0/1 interior: ordered triples (core,marked)",
          triples(x[0]+y[0]),triples(x[1]+y[1]))
```

