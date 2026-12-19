```python
from pathlib import Path
from tempfile import mkdtemp
from collections import Counter
import os

work = Path(mkdtemp(prefix="quad-annuli-", dir=".")).resolve()
src = r'''
from itertools import combinations, product, permutations
from collections import Counter, defaultdict

def dihedral():
    return [tuple((a+s*i)%4 for i in range(4)) for a in range(4) for s in (1,-1)]

D4 = dihedral()
def faces_key(faces):
    return tuple(sorted(tuple(sorted(f)) for f in faces))

def annuli():
    # Cut at a cross edge. Each triangle advances along one of the two rims.
    # Both rims are numbered in the same angular direction.
    result = set()
    for inc in combinations(range(8),4):
        for j0 in range(4):
            i,j = 0,j0
            seen,faces = set(),[]
            for k in range(8):
                if (i,j) in seen: break
                seen.add((i,j))
                if k in inc:
                    h = (i+1)%4
                    faces.append((i,h,4+j))
                    i = h
                else:
                    h = (j+1)%4
                    faces.append((i,4+j,4+h))
                    j = h
            if len(seen)==8:
                assert (i,j)==(0,j0)
                result.add(faces_key(faces))
    return sorted(result)

def rim_maps():
    return [a+tuple(4+j for j in b) for a,b in product(D4,repeat=2)]

def mapped(F,p):
    return faces_key(tuple(p[x] for x in f) for f in F)

def annulus_orbits():
    maps = rim_maps()
    cores = sorted({min(mapped(F,p) for p in maps) for F in annuli()})
    out=[]
    for F in cores:
        acts=set()
        for p in maps:
            if mapped(F,p)==F:
                acts.add(tuple(F.index(tuple(sorted(p[x] for x in f))) for f in F))
        def mm(m,a):
            return sum(1<<a[k] for k in range(8) if m>>k&1)
        reps=[m for m in range(256) if m==min(mm(m,a) for a in acts)]
        out.append((F,sorted(acts),reps))
    return out

# A disk core is obtained by deleting a degree-four vertex from a sphere
# triangulation. Use rooted rotation systems, not a graph hash, for deduplication.
def rotations(F):
    n=max(max(f) for f in F)+1
    succ=[{} for _ in range(n)]
    for f in F:
        for i in range(3):
            a,b,c=f[i],f[(i+1)%3],f[(i+2)%3]
            succ[a][b]=c
    return succ

def canonical(F,root=None,return_map=False):
    succ=rotations(F)
    deg=list(map(len,succ))
    starts=[(v,w) for v in (range(len(succ)) if root is None else [root]) for w in succ[v]]
    md=min((deg[v],deg[w]) for v,w in starts)
    starts=[(v,w) for v,w in starts if (deg[v],deg[w])==md]
    best=None
    for table in (succ,[{y:x for x,y in a.items()} for a in succ]):
        for v,w in starts:
            queue=[(v,w)]
            ids={v:0}
            rows=[]
            for x,y in queue:
                row=[]
                for _ in range(deg[x]):
                    if y not in ids:
                        ids[y]=len(ids)
                        queue.append((y,x))
                    row.append(ids[y])
                    y=table[x][y]
                rows.append(tuple(row))
            key=tuple(rows)
            if best is None or key<best:
                best=key
                bestmap=ids
    return (best,bestmap) if return_map else best

def sphere_order(n):
    # The flip graph of simple sphere triangulations at fixed order is connected.
    faces=[(0,1,2),(0,3,1),(1,3,2),(2,3,0)]
    for v in range(4,n):
        a,b,c=faces.pop()
        faces.extend([(a,b,v),(b,c,v),(c,a,v)])
    todo=[faces]
    seen={canonical(faces)}
    for F in todo:
        yield F
        incident={}
        for t,f in enumerate(F):
            for i in range(3):
                a,b,c=f[i],f[(i+1)%3],f[(i+2)%3]
                incident[a,b]=(t,c)
        for (a,b),(t,c) in incident.items():
            if a>=b: continue
            u,d=incident[b,a]
            if (c,d) in incident: continue
            G=F.copy()
            G[t],G[u]=(c,d,b),(d,c,a)
            k=canonical(G)
            if k not in seen:
                seen.add(k)
                todo.append(G)

def disk_order(n):
    disks=[]
    ns=0
    for F in sphere_order(n+1):
        ns+=1
        R=rotations(F)
        seen=set()
        for v,row in enumerate(R):
            if len(row)!=4: continue
            k=canonical(F,v)
            if k in seen: continue
            seen.add(k)
            b=min(row)
            rim=[]
            for _ in range(4):
                rim.append(b)
                b=row[b]
            verts=rim+[x for x in range(n+1) if x!=v and x not in rim]
            ids={old:new for new,old in enumerate(verts)}
            disks.append(faces_key(tuple(ids[x] for x in f) for f in F if v not in f))
    return ns,disks
'''
(work/"quad.py").write_text(src)
exec(src)
import pickle
A=annulus_orbits()
print("work:",work)
print("angularly oriented labeled annuli:",len(annuli()))
print("annulus orbits, symmetry orders, marked orbits:",
      [(len(acts),len(reps)) for F,acts,reps in A])
print("total marked orbits (inner/outer not interchangeable):",sum(len(t[2]) for t in A))
cores=[]
for n in range(4,11):
    ns,B=disk_order(n)
    print("disk order",n,"sphere parents",ns,"disk cores",len(B),flush=True)
    cores+=B
assert len(cores)==3674
with (work/"cores.pkl").open("wb") as f: pickle.dump(cores,f)
print("cores",len(cores),"markings",sum(1<<len(F) for F in cores))
```
