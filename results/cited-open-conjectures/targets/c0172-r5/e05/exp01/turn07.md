```python
from itertools import product, permutations, combinations
from functools import cache
from collections import Counter, deque
import networkx as nx
from pysat.solvers import Solver

# Independently verify the arbitrary-length path transfers against direct
# tile enumeration, and the cyclic representatives against actual graphs.
# Also handle two sectors: poles can have degree 2, and either diagonal
# (not just PQ) can occur twice before simplification.
C = range(4)
sat = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
pool, ids = [], {}
def intern(rows):
    groups = {}
    for l,r,x,y,p,q in rows:
        m = sat[x] | (sat[y]<<4) | (sat[p]<<8) | (sat[q]<<12)
        groups.setdefault((l,r),set()).add(m)
    out = []
    for (l,r),ms in sorted(groups.items()):
        best = []
        for m in sorted(ms,key=lambda m:(-m.bit_count(),m)):
            if not any((m&b)==m for b in best):
                best.append(m)
        out.extend((l,r,m&15,(m>>4)&15,(m>>8)&15,m>>12) for m in sorted(best))
    key = tuple(out)
    if key not in ids:
        ids[key]=len(pool)
        pool.append(key)
    return ids[key]

@cache
def tile(a):
    N = [set() for _ in C]
    def edge(u,v):
        N[u].add(v); N[v].add(u)
    for u,v in product((0,1),(2,3)):
        edge(u,v)
    marks = []
    if a!="_":
        i,j,s,t = (2,3,0,1) if a[0]=="V" else (0,1,2,3)
        ds = tuple(map(int,a[1:]))
        path = [i]+list(range(4,3+len(ds)))+[j]
        N.extend(set() for _ in ds[1:])
        for x,y,d in zip(path,path[1:],ds):
            edge(x,y)
            for k,z in enumerate((s,t)):
                edge(x,z); edge(y,z)
                if d&(1<<k):
                    marks.append((x,y,z))
    core = len(N)
    for tri in marks:
        m=len(N); N.append(set())
        for u in tri:
            edge(m,u)
    return tuple(map(frozenset,N)),core,tuple(marks)

@cache
def direct(a,e):
    N,core,marks = tile(a)
    out = set()
    for free in product(C,repeat=core-2):
        c = [0,e,*free]
        for x,y,z in marks:
            if len({c[x],c[y],c[z]})<3:
                break
            c.append(6-c[x]-c[y]-c[z])
        else:
            ms = [sum(1<<j for j in {c[u] for u in nn}) for nn in N[:core]]
            if all(ms[i].bit_count()>=min(3,len(N[i])) for i in range(4,core)):
                out.add((c[2],c[3],ms[2],ms[3],ms[0],ms[1]))
    return intern(out)

@cache
def append(A,B,t):
    by=[[] for _ in C]
    for s,r,z,w,u,v in pool[B]:
        by[s].append((r,z,w,u,v))
    return intern((l,r,x,w,p|u,q|v) for l,s,x,y,p,q in pool[A]
                  for r,z,w,u,v in by[s] if (y|z).bit_count()>=t)

maps=[(f,tuple(sum(1<<f[i] for i in C if (m>>i)&1) for m in range(16)))
      for f in permutations(C)]
@cache
def transpose(A,B):
    rows=[[],[]]
    for e,J in enumerate((A,B)):
        for l,r,x,y,p,q in pool[J]:
            for f,m in maps:
                if f[l]==0 and f[r] in (0,1):
                    rows[f[r]].append((f[0],f[e],m[p],m[q],m[x],m[y]))
    return tuple(intern(rr) for rr in rows)

unit=[tuple(direct("V"+str(d),e) for e in (0,1)) for d in C]
todo=deque((A,B,1,str(i)) for i,(A,B) in enumerate(unit))
seen=set()
letters, two_letters = {}, {}
def register(a,A,B):
    N,_,_=tile(a)
    p,q,l,r=(len(nn)==2 for nn in N[:4])
    g,h,v=int(a=="_"),int(a.startswith("H") and len(a)==2),int(a.startswith("V") and len(a)==2)
    letters.setdefault((l,r,A,B,g,h),a)
    two_letters.setdefault((l,r,A,B,g,h,p,q,v),a)
register("_",direct("_",0),direct("_",1))
while todo:
    A,B,n,w=todo.popleft()
    if (A,B,n) in seen:
        continue
    seen.add((A,B,n))
    for axis,expected in (("V",(A,B)),("H",transpose(A,B))):
        a=axis+w
        assert tuple(direct(a,e) for e in (0,1))==expected,a
        register(a,*expected)
    for d,(U,V) in enumerate(unit):
        todo.append((append(A,U,3),append(B,V,3),2,w+str(d)))
print("Directly checked path representatives, orientations, pole cases:",
      len(seen),2,2,flush=True)

@cache
def close(A,t,tp=3,tq=3):
    return any(l==r and (x|y).bit_count()>=t and p.bit_count()>=tp and q.bit_count()>=tq
               for l,r,x,y,p,q in pool[A])

def graph(w):
    n=len(w)
    N=[set() for _ in range(2+n)]
    for i,a in enumerate(w):
        T=tile(a)[0]
        vs=[0,1,2+i,2+(i+1)%n]+list(range(len(N),len(N)+len(T)-4))
        N.extend(set() for _ in T[4:])
        for j,nn in enumerate(T):
            N[vs[j]].update(vs[k] for k in nn)
    assert all(v not in nn and all(v in N[u] for u in nn) for v,nn in enumerate(N))
    return N

def verify(w,deficit,pred):
    N=graph(w)
    assert sum(map(len,N))==2*(3*len(N)-6-deficit),(w,deficit)
    G=nx.Graph({i:list(nn) for i,nn in enumerate(N)})
    planar,emb=nx.check_planarity(G)
    assert planar,w
    used=set()
    faces=[emb.traverse_face(u,v,used) for u in emb for v in emb[u] if (u,v) not in used]
    assert sorted(map(len,faces))==[3]*(len(faces)-deficit)+[4]*deficit,w
    def var(v,c):
        return 1+4*v+c
    with Solver(name="g3") as s:
        for i,nn in enumerate(N):
            s.add_clause([var(i,c) for c in C])
            for c,d in combinations(C,2):
                s.add_clause([-var(i,c),-var(i,d)])
            for small in combinations(C,min(3,len(nn))-1):
                s.add_clause([var(j,c) for j in nn for c in C if c not in small])
        for e in (0,1):
            ok=s.solve(assumptions=[var(0,0),var(1,e)])
            assert ok==pred[e],(w,e,pred,ok)
            if ok:
                model=set(s.get_model())
                c=[next(t for t in C if var(i,t) in model) for i in range(len(N))]
                assert all(len({c[i] for i in nn})>=min(3,len(nn)) for nn in N)
    assert any(pred),w

queue=deque(((*k,1),(a,)) for k,a in letters.items())
visited=set()
long_counts=Counter()
while queue:
    key,w=queue.popleft()
    if key in visited:
        continue
    visited.add(key)
    l,r,A,B,g,h,n=key
    deficit=g+max(0,h-1)
    if n==3:
        t=2 if l and r else 3
        pred=close(A,t),close(B,t)
        verify(w,deficit,pred)
        long_counts[deficit,*pred]+=1
    for (s,z,U,V,d,e),a in letters.items():
        G,H=g+d,h+e
        if G+max(0,H-1)<=1:
            t=2 if r and s else 3
            k=(l,z,append(A,U,t),append(B,V,t),G,H,min(3,n+1))
            if k not in visited:
                queue.append((k,w+(a,)))
print("n>=3: states / independently checked closed representatives / outcomes:",
      len(visited),sum(long_counts.values()),sorted(long_counts.items()),flush=True)

short_counts=Counter()
representatives={}
for (k,a),(j,b) in product(two_letters.items(),repeat=2):
    l,r,A,B,g,h,p,q,v=k
    s,z,U,V,d,e,i,jb,f=j
    deficit=g+d+int(h and e)+int(v and f)
    if deficit>1:
        continue
    t=2 if r and s else 3
    F,J=append(A,U,t),append(B,V,t)
    thresholds=(2 if l and z else 3,2 if p and i else 3,2 if q and jb else 3)
    pred=close(F,*thresholds),close(J,*thresholds)
    short_counts[deficit,*pred]+=1
    representatives.setdefault((F,J,thresholds,deficit),((a,b),pred))
for (_,_,_,deficit),(w,pred) in representatives.items():
    verify(w,deficit,pred)
print("n=2: tagged generators / ordered admissible pairs / independent checks:",
      len(two_letters),sum(short_counts.values()),len(representatives))
print("n=2 outcomes (deficit,equal,unequal):",sorted(short_counts.items()))
```
