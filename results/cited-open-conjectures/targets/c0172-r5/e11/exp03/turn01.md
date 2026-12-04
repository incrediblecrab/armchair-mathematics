```python
from pathlib import Path

src = r'''
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

def tri(*vs):
    return tuple(sorted(vs))

G = tuple(sorted(tri(*f) for f in [
    (0,1,2),(0,1,7),(0,7,6),(0,6,5),(0,5,4),(0,4,3),(0,3,2),
    (3,4,11),(3,11,2),(5,4,12),(5,12,6),
    (1,9,7),(7,9,13),(13,9,8),(8,9,1),
    (4,11,12),(11,12,10),(2,11,10),(6,12,10),(6,10,13),
    (6,13,7),(13,10,8),(2,10,8),(2,8,1)]))
K = {3,5,9}
A1 = list(range(14))
A2 = [1,0,2] + list(range(14,25))
A3 = [0,A2[7],1] + list(range(25,36))
BK = {p[v] for p in (A1,A2,A3) for v in K}
BF = []
for p,j in [(A1,1),(A2,1),(A3,2)]:
    BF += [tri(*(p[v] for v in f)) for f in G if not (0 in f and j in f)]
Z1,Z4 = A1[7],A3[3]
ABF = {tri(0,1,Z1),tri(0,1,Z4)}
B = tuple(sorted(BF + list(ABF)))

def geometry(F,boundary):
    E = Counter(e for f in F for e in combinations(f,2))
    V = set().union(*F)
    assert len(set(F)) == len(F) and all(len(set(f)) == 3 for f in F)
    assert max(E.values()) <= 2
    bd = [e for e,w in E.items() if w==1]
    assert len(bd)==boundary and len(V)-len(E)+len(F)==(1 if bd else 2)
    if bd:
        adj = {}
        for u,v in bd:
            adj.setdefault(u,[]).append(v)
            adj.setdefault(v,[]).append(u)
        assert all(len(q)==2 for q in adj.values())
        u = next(iter(adj)); prev = None; walk = []
        while u not in walk:
            walk.append(u)
            v = next(v for v in adj[u] if v!=prev)
            prev,u = u,v
        assert u==walk[0] and len(walk)==len(bd)
    return E

def slits():
    for v in sorted(K):
        link = {}
        for f in G:
            if v in f:
                x,y = sorted(set(f)-{v})
                link.setdefault(x,[]).append(y)
                link.setdefault(y,[]).append(x)
        x = min(link)
        r = [x,min(link[x])]
        while len(r)<4:
            r.append(next(t for t in link[r[-1]] if t!=r[-2]))
        assert r[0] in link[r[-1]] and len(set(r))==len(link)==4
        for i in range(2):
            x,w,y = (r[(i+j)%4] for j in range(3))
            F = tuple(sorted(tri(*(14 if t==v and w in f else t for t in f)) for f in G))
            yield (x,v,y),F,tuple(f for f in F if not (set(f)&(K|{14})))

def guarded():
    F0 = set(B)-ABF
    F = tuple(sorted(F0 | {tri(0,Z1,36),tri(1,Z1,36)}))
    return F,tuple(sorted(f for f in F0 if not BK.intersection(f)))

def neighbors(F):
    n = 1+max(max(f) for f in F)
    N = [set() for _ in range(n)]
    for f in F:
        for x,y in combinations(f,2):
            N[x].add(y); N[y].add(x)
    return N

def verify_tips(N,faces,M,c):
    T = [set(z) for z in N]
    col = list(c)
    for i in M:
        f=faces[i]
        missing = {0,1,2,3}-{c[v] for v in f}
        assert len(missing)==1
        for v in f: T[v].add(len(T))
        T.append(set(f))
        col.append(missing.pop())
    assert all(len({col[w] for w in ns})>=min(3,len(ns)) for ns in T)

def search(F,faces):
    N = neighbors(F)
    n,h = len(N),len(faces)
    inc = [[i for i,f in enumerate(faces) if v in f] for v in range(n)]
    X = lambda v,k: 1+4*v+k
    R = [4*n+1+i for i in range(h)]
    T = [4*n+h+1+v for v in range(n)]
    M = [5*n+h+1+i for i in range(h)]
    W = [1+i for i in range(h)]
    U = [h+1+v for v in range(n)]
    with Solver(name='g4') as s, Solver(name='g4') as outer:
        for v in range(n):
            xs = [X(v,k) for k in range(4)]
            s.add_clause(xs)
            for x,y in combinations(xs,2): s.add_clause([-x,-y])
            s.add_clause([T[v]]+[M[i] for i in inc[v]])
            if N[v]:
                for small in combinations(range(4),min(3,len(N[v]))-1):
                    s.add_clause([-T[v]] + [X(w,k) for w in sorted(N[v])
                                             for k in range(4) if k not in small])
            outer.add_clause([U[v]]+[W[i] for i in inc[v]])
            for i in inc[v]: outer.add_clause([-U[v],-W[i]])
        s.add_clause([X(0,0)])
        for i,f in enumerate(faces):
            s.add_clause([-M[i],R[i]])
            for x,y in combinations(f,2):
                for k in range(4): s.add_clause([-R[i],-X(x,k),-X(y,k)])
        def read():
            pos=set(q for q in s.get_model() if q>0)
            c=tuple(next(k for k in range(4) if X(v,k) in pos) for v in range(n))
            rain={i for i,f in enumerate(faces) if len({c[v] for v in f})==3}
            deficient={v for v in range(n) if len({c[w] for w in N[v]})<min(3,len(N[v]))}
            return c,rain,deficient
        ws=[]
        universal=s.solve(assumptions=R+T)
        while outer.solve():
            if not ws: mask=set(range(h))
            else:
                om=set(outer.get_model())
                mask={i for i,w in enumerate(W) if w in om}
            if universal:
                c,rain,ds=read()
            else:
                a=[m if i in mask else -m for i,m in enumerate(M)]
                if s.solve(assumptions=a+R): lock=a+R
                elif s.solve(assumptions=a+T): lock=a+T
                elif s.solve(assumptions=a): lock=a
                else: return False,ws,sorted(mask)
                c,rain,ds=read()
                # Enlarge a witness's covered collection without ever shrinking it.
                keep=set(lock)|{R[i] for i in rain}|{T[v] for v in range(n) if v not in ds}
                for lit in T+R:
                    if lit not in keep and s.solve(assumptions=sorted(keep)+[lit]):
                        c,rain,ds=read()
                        keep.update(R[i] for i in rain)
                        keep.update(T[v] for v in range(n) if v not in ds)
                assert mask <= rain and all(mask.intersection(inc[v]) for v in ds)
            verify_tips(N,faces,mask,c)
            ws.append((c,rain,ds))
            outer.add_clause([W[i] for i in range(h) if i not in rain]+[U[v] for v in ds])
        return True,ws,None
'''
p = Path("puncture_14b_census_6f2a.py")
if p.exists():
    assert p.read_text()==src
else:
    with p.open("x") as f: f.write(src)
from puncture_14b_census_6f2a import *
print("sphere checks:",len(geometry(G,0)),len(geometry(B,0)),
      "critical vertices",sorted(BK),flush=True)
cases=list(slits())+[("guarded ab",*guarded())]
for label,F,faces in cases:
    geometry(F,4)
    ok,ws,bad=search(F,faces)
    print(label,"eligible",len(faces),"masks",2**len(faces),"exhausted",ok,
          "witnesses",len(ws),"first",''.join(map(str,ws[0][0])) if ws else None,
          "first nonrainbow,deficient",(len(faces)-len(ws[0][1]),sorted(ws[0][2])) if ws else None,
          "rejected mask",None if bad is None else [faces[i] for i in bad],flush=True)
```
