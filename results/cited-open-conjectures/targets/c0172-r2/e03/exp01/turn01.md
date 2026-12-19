```python
import tempfile, pathlib, time

work = pathlib.Path(tempfile.mkdtemp(prefix="guard-disks-", dir=".")).resolve()
src = r'''
from itertools import combinations
from collections import Counter
import time, json
from pysat.solvers import Minisat22

K4 = ((1,2,3),(0,3,2),(0,1,3),(0,2,1))
sphere_counts = {4:1,5:1,6:2,7:5,8:14,9:50,10:233,11:1249,12:7595}

def splits(R):
    # Inverse of contracting uw. The two endpoints of the transferred
    # link interval remain neighbors of both u and the new vertex w.
    w = len(R)
    for u,row in enumerate(R):
        for i,j in combinations(range(len(row)),2):
            a,b = row[i],row[j]
            T = list(R)
            T[u] = (a,w,b) + row[j+1:] + row[:i]
            T.append(row[i:j+1] + (u,))
            for x in row[i+1:j]:
                T[x] = tuple(w if y==u else y for y in R[x])
            k = R[a].index(u)
            T[a] = R[a][:k]+(w,)+R[a][k:]
            k = R[b].index(u)+1
            T[b] = R[b][:k]+(w,)+R[b][k:]
            yield tuple(T)

def canon(R, root=None):
    # An oriented root dart determines the entire traversal. Minimize
    # over eligible darts and both global orientations, not local reversals.
    n = len(R)
    d = tuple(map(len,R))
    roots = [root] if root is not None else [u for u in range(n) if d[u]==min(d)]
    least = min(d[v] for u in roots for v in R[u])
    best = None
    for u in roots:
        for v in R[u]:
            if d[v]!=least: continue
            for sign in (1,-1):
                ids = [-1]*n
                ids[u] = 0
                todo = [(u,v)]
                out = []
                for x,p in todo:
                    row = R[x]
                    k = row.index(p)
                    rr = row[k:]+row[:k]
                    if sign<0: rr = rr[:1]+rr[:0:-1]
                    out.append(len(rr))
                    for y in rr:
                        if ids[y]<0:
                            ids[y]=len(todo)
                            todo.append((y,x))
                        out.append(ids[y])
                key = bytes(out)
                if best is None or key<best: best=key
    return best

def sphere_faces(R):
    n=len(R)
    faces=[]
    for u,row in enumerate(R):
        assert len(row)==len(set(row)) and u not in row
        for i,v in enumerate(row):
            w=row[(i+1)%len(row)]
            assert R[v][(R[v].index(w)+1)%len(R[v])] == u
            if u<min(v,w): faces.append((u,v,w))
    assert len(faces)==2*n-4 and len(set(tuple(sorted(t)) for t in faces))==len(faces)
    return faces

def grow(spheres):
    nxt={}
    for R in spheres:
        for T in splits(R):
            key=canon(T)
            if key not in nxt: nxt[key]=T
    return [nxt[k] for k in sorted(nxt)]

def disks(R):
    face=sphere_faces(R)
    seen=set()
    for x in range(len(R)):
        k=canon(R,x)
        if k in seen: continue
        seen.add(k)
        lab=lambda v:v-(v>x)
        D=tuple(tuple(lab(w) for w in row if w!=x) for u,row in enumerate(R) if u!=x)
        F=tuple(sorted(tuple(sorted(map(lab,t))) for t in face if x not in t))
        outer=tuple(map(lab,R[x]))
        assert len(F)==2*len(D)-2-len(outer)
        yield D,F,outer

def direct(D,F,M,c):
    A=[list(row) for row in D]; colors=list(c)
    for i in M:
        t=F[i]
        s={c[v] for v in t}
        assert len(s)==3
        g=len(A)
        for v in t: A[v].append(g)
        A.append(list(t)); colors.append((set(range(4))-s).pop())
    assert all(len({colors[w] for w in row})>=min(3,len(row)) for row in A)

def cover(D,F,outer):
    n,h=len(D),len(F)
    inc=[[i for i,t in enumerate(F) if v in t] for v in range(n)]
    X=lambda v,k:4*v+k+1
    P=[4*n+v+1 for v in range(n)]
    Q=[5*n+i+1 for i in range(h)]
    C=[]
    for v,row in enumerate(D):
        C.append([X(v,k) for k in range(4)])
        C.extend([-X(v,k),-X(v,l)] for k,l in combinations(range(4),2))
        t=min(3,len(row))
        if t:
            for S in combinations(range(4),t-1):
                C.append([-P[v]]+[X(w,k) for w in row for k in range(4) if k not in S])
    for i,tri in enumerate(F):
        for u,v in combinations(tri,2):
            C.extend([-Q[i],-X(u,k),-X(v,k)] for k in range(4))
    # Mark variables 1..h. U[v] iff no marked triangle touches v.
    U=[h+v+1 for v in range(n)]
    A=[]
    for v,ii in enumerate(inc):
        A.append([U[v]]+[i+1 for i in ii])
        A.extend([-U[v],-(i+1)] for i in ii)
    steps=0
    with Minisat22(bootstrap_with=C) as col, Minisat22(bootstrap_with=A) as mark:
        col.set_phases(P+Q)
        while mark.solve():
            mm=set(mark.get_model())
            M=[i for i in range(h) if i+1 in mm]
            untouched=[v for v in range(n) if U[v] in mm]
            reqP=[P[v] for v in untouched]
            reqQ=[Q[i] for i in M]
            # Try stronger assumptions only for a wider cover. The last
            # attempt is always the exact, unrestricted extension test.
            if not (col.solve(assumptions=reqP+Q) or col.solve(assumptions=P+reqQ)
                    or col.solve(assumptions=reqP+reqQ)):
                return {"rotation":D,"outer":outer,"faces":F,"marks":M}
            model=set(col.get_model())
            c=[next(k for k in range(4) if X(v,k) in model) for v in range(n)]
            direct(D,F,M,c)
            B=[v for v,row in enumerate(D) if len({c[w] for w in row})<min(3,len(row))]
            NR=[i for i,t in enumerate(F) if len({c[w] for w in t})<3]
            block=[U[v] for v in B]+[i+1 for i in NR]
            assert all(lit not in mm for lit in block)
            mark.add_clause(block)
            steps+=1
    return steps

def run(last,seconds):
    start=time.monotonic()
    spheres=[K4]
    # The exceptional 3-vertex sphere yields a single edge and no bounded face.
    assert cover(((1,),(0,)),(),(0,1))==1
    print("core=2 disks=1 markings=1 covers=1",flush=True)
    for n in range(3,last+1):
        assert len(spheres)==sphere_counts[n+1]
        hist=Counter(); masks=0; hardest=None
        for R in spheres:
            for D,F,outer in disks(R):
                if time.monotonic()-start>seconds:
                    print("PARTIAL core",n,"disks",sum(hist.values()),"markings",masks,
                          "cover histogram",sorted(hist.items()),flush=True)
                    return
                s=cover(D,F,outer)
                if isinstance(s,dict):
                    print("CANDIDATE",json.dumps(s),flush=True); return
                if hardest is None or s>hardest[0]: hardest=(s,D,outer,F)
                hist[s]+=1
                masks+=1<<len(F)
        print("COMPLETE core",n,"spheres",len(spheres),"disks",sum(hist.values()),
              "markings",masks,"one-coloring disks",hist[1],
              "witnesses",sum(k*v for k,v in hist.items()),"max covers",max(hist),
              "seconds",round(time.monotonic()-start,2),flush=True)
        if n==last or time.monotonic()-start>seconds: return
        spheres=grow(spheres)
'''
path = work/"experiment.py"
path.write_text(src, encoding="ascii")
print("Reusable module:",path,flush=True)
ns={}
exec(compile(src,str(path),"exec"),ns)
ns["run"](10,235)
```
