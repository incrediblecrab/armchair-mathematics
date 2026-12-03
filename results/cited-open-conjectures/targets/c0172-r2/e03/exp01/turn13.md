```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Minisat22
import json, time

# Test which separating-triangle interiors can be treated as a single guard.
# A strong replacement supplies all three triangle corners from inside the
# patch, for any prescribed rainbow coloring, as well as all interior vertices.
# No strong-interface failure will be counted as a conjecture counterexample.
start=time.monotonic()
K4=((1,2,3),(0,3,2),(0,1,3),(0,2,1))

def dart(R,u,v,s):
    ids={u:0}; q=[(u,v)]; out=[]
    for x,p in q:
        row=R[x]; j=row.index(p); out.append(len(row))
        for i in range(len(row)):
            y=row[(j+s*i)%len(row)]
            if y not in ids: ids[y]=len(q); q.append((y,x))
            out.append(ids[y])
    return bytes(out)

def canon(R):
    d=list(map(len,R)); md=min(d)
    m=min(d[v] for u,row in enumerate(R) if d[u]==md for v in row)
    return min(dart(R,u,v,s) for u,row in enumerate(R) if d[u]==md
               for v in row if d[v]==m for s in (-1,1))

def grow(S):
    out={}
    for R in S:
        w=len(R)
        for u,r in enumerate(R):
            for i,j in combinations(range(len(r)),2):
                a,b=r[i],r[j]
                md=min(j-i+2,len(r)-j+i+2)
                if any(len(R[v])+(v in (a,b))<md for v in range(w) if v!=u): continue
                T=list(R); T[u]=(a,w,b)+r[j+1:]+r[:i]; T.append(r[i:j+1]+(u,))
                for x in r[i+1:j]: T[x]=tuple(w if y==u else y for y in R[x])
                z=R[a].index(u); T[a]=R[a][:z]+(w,)+R[a][z:]
                z=R[b].index(u)+1; T[b]=R[b][:z]+(w,)+R[b][z:]
                T=tuple(T); out.setdefault(canon(T),T)
    return list(out.values())

def face_roots(R):
    faces=set()
    for u,row in enumerate(R):
        for j,v in enumerate(row):
            w=row[(j+1)%len(row)]
            assert R[v][(R[v].index(w)+1)%len(R[v])]==u
            faces.add(tuple(sorted((u,v,w))))
    assert len(faces)==2*len(R)-4
    seen=set()
    for t in sorted(faces):
        # The two other corners are exactly the first TWO neighbors in
        # the root traversal, so the code identifies the selected face.
        keys=[]
        for u in t:
            row=R[u]
            for v in t:
                if v==u: continue
                w=next(w for w in t if w not in (u,v))
                j=row.index(v); s=1 if row[(j+1)%len(row)]==w else -1
                assert row[(j+s)%len(row)]==w
                keys.append(dart(R,u,v,s))
        key=min(keys)
        if key in seen: continue
        seen.add(key)
        yield t,tuple(sorted(faces-{t}))

def recover(model,n):
    m=set(model)
    return [next(k for k in range(4) if 4*v+k+1 in m) for v in range(n)]

def check(R,F,M,c,required):
    n=len(R); G=[list(row) for row in R]; d=c[:]
    for j in M:
        t=F[j]; s={c[w] for w in t}
        assert len(s)==3
        g=len(d); d.append(6-sum(s)); G.append(list(t))
        for w in t: G[w].append(g)
    seen=[len({d[w] for w in row}) for row in G]
    assert all(seen[v]>=min(3,len(G[v])) for v in [*required,*range(n,len(G))])
    return d,seen

def cover(R,t,F):
    n=len(R);h=len(F)
    X=lambda v,k:4*v+k+1
    P=[4*n+v+1 for v in range(n)]; Q=[5*n+j+1 for j in range(h)]
    U=[h+v+1 for v in range(n)]
    C=[]; A=[]
    for v,row in enumerate(R):
        C.append([X(v,k) for k in range(4)])
        C.extend([-X(v,k),-X(v,l)] for k,l in combinations(range(4),2))
        for s in combinations(range(4),min(3,len(row))-1):
            C.append([-P[v]]+[X(w,k) for w in row for k in range(4) if k not in s])
        ii=[j+1 for j,f in enumerate(F) if v in f]
        A.append([U[v]]+ii); A.extend([-U[v],-i] for i in ii)
    for j,f in enumerate(F):
        for v,w in combinations(f,2):
            C.extend([-Q[j],-X(v,k),-X(w,k)] for k in range(4))
    anchor=[X(v,k) for k,v in enumerate(t)]
    steps=0
    with Minisat22(bootstrap_with=C) as col, Minisat22(bootstrap_with=A) as mark:
        col.set_phases(P+Q)
        while mark.solve():
            mm=set(mark.get_model())
            M=[j for j in range(h) if j+1 in mm]
            cp=[p for p,u in zip(P,U) if u in mm]; cq=[Q[j] for j in M]
            tries=([P+Q] if not steps else [])+[cp+Q,P+cq,cp+cq]
            tried=set()
            for a in tries:
                k=tuple(a)
                if k not in tried and col.solve(assumptions=anchor+a): break
                tried.add(k)
            else:
                required=[v for v in range(n) if v not in t]
                profiles={}
                for mask in range(8):
                    req=required+[v for i,v in enumerate(t) if mask>>i&1]
                    pp=[P[v] for v in req if U[v] in mm]
                    if col.solve(assumptions=anchor+pp+cq):
                        c=recover(col.get_model(),n)
                        check(R,F,M,c,req)
                        profiles[mask]=c
                unrestricted=None
                if col.solve(assumptions=cp+cq):
                    c=recover(col.get_model(),n)
                    unrestricted=check(R,F,M,c,range(n))
                print("STRONG INTERFACE FAILURE" if unrestricted else "CANDIDATE",
                      json.dumps(dict(rotation=R,outer=t,marked=[F[j] for j in M],
                        rainbow_anchor_feasible_corner_subsets=sorted(profiles),
                        unrestricted_colors_and_open_diversities=unrestricted)),flush=True)
                return None
            c=recover(col.get_model(),n)
            assert [c[v] for v in t]==[0,1,2]
            check(R,F,M,c,range(n))
            block=[U[v] for v,row in enumerate(R) if len({c[w] for w in row})<min(3,len(row))]
            block += [j+1 for j,f in enumerate(F) if len({c[w] for w in f})<3]
            assert not set(block)&mm
            mark.add_clause(block); steps+=1
    return steps

S=[K4]
for n,expected in enumerate((1,1,2,5,14,50,233,1249,7595),4):
    assert len(S)==expected
    hist=Counter()
    for j,R in enumerate(S):
        if time.monotonic()-start>258:
            print("PARTIAL core",n,"spheres",j,"strong face-rooted disks",sum(hist.values()),flush=True)
            raise SystemExit
        for t,F in face_roots(R):
            s=cover(R,t,F)
            if s is None:
                print("first strong-interface failure order",n,"completed rooted prefix",sum(hist.values()),flush=True)
                raise SystemExit
            hist[s]+=1
    print("ALL STRONG core",n,"spheres",len(S),"face-rooted disks",sum(hist.values()),
          "marked disks",sum(hist.values())*(1<<(2*n-5)),"universal",hist[1],
          "witnesses",sum(k*v for k,v in hist.items()),"max",max(hist),
          "seconds",round(time.monotonic()-start,2),flush=True)
    if n<12: S=grow(S)
```
