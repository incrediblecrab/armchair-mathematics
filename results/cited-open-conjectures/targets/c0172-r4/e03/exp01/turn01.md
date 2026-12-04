```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="stellation_"))
print("Workspace:", work, flush=True)
src = r'''
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
import time, pickle

def rotations(F):
    n = 1 + max(max(f) for f in F)
    s = [{} for _ in range(n)]
    for a,b,c in F:
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            assert j not in s[i]
            s[i][j] = k
    R = []
    for m in s:
        v = next(iter(m))
        q = [v]
        while m[q[-1]] != v:
            q.append(m[q[-1]])
        assert len(q) == len(m)
        R.append(tuple(q))
    return R

def canon(R, root=None):
    D = list(map(len,R))
    counts = Counter(D)
    sel = min(counts, key=lambda x:(counts[x],x))
    roots = [root] if root is not None else [a for a,d in enumerate(D) if d==sel]
    flags = [(D[a],D[b],D[R[a][(j+h)%D[a]]],a,j,h)
             for a in roots for j,b in enumerate(R[a]) for h in (1,-1)]
    first = min(f[:3] for f in flags)
    best = None
    for da,db,dc,a,j,h in flags:
        if (da,db,dc)!=first: continue
        order,par,ids = [a],[R[a][j]],{a:0}
        code = bytearray()
        for i,v in enumerate(order):
            q = R[v]
            start = q.index(par[i])
            code.append(len(q))
            for z in range(len(q)):
                w = q[(start+h*z)%len(q)]
                if w not in ids:
                    ids[w] = len(order)
                    order.append(w)
                    par.append(v)
                code.append(ids[w])
        if best is None or code < best: best = code
    return bytes(best)

def gen(parents):
    out = {}
    for F in parents:
        R = rotations(F)
        n = len(R)
        for w,q in enumerate(R):
            d = len(q)
            for s in range(2,min(4,d)+1):
                for i in range(d):
                    p = [q[(i+j)%d] for j in range(s)]
                    if s==2 and w>min(p): continue
                    rm = {frozenset((w,x,y)) for x,y in zip(p,p[1:])}
                    T = tuple(f for f in F if frozenset(f) not in rm)
                    T += tuple((n,x,y) for x,y in zip(p,p[1:]))
                    T += ((w,p[0],n),(w,n,p[-1]))
                    k = canon(rotations(T))
                    if k not in out: out[k] = T
    return list(out.values())

def disks(F):
    R = rotations(F)
    n = len(R)
    seen = set()
    for a,q in enumerate(R):
        if not (4<=len(q)<n-1): continue
        key = canon(R,a)
        if key in seen: continue
        seen.add(key)
        ren = lambda x:x-(x>a)
        faces = tuple(tuple(ren(x) for x in f) for f in F if a not in f)
        yield tuple(ren(x) for x in q), faces

def setup(B,F):
    n = max(max(f) for f in F)+1
    N = [set() for _ in range(n)]
    I = [[] for _ in range(n)]
    for i,f in enumerate(F):
        for v in f:
            N[v].update(w for w in f if v!=w)
            I[v].append(i)
    assert sum(map(len,N)) == 2*(3*n-3-len(B))
    assert len(F) == 2*n-2-len(B)
    return N,I

def cover(B,F):
    N,I = setup(B,F)
    n,m = len(N),len(F)
    x = lambda v,c:1+4*v+c
    r = lambda i:1+4*n+i
    g = lambda v:1+4*n+m+v
    u = lambda v:1+m+v
    rounds = 0
    with Solver(name='g4') as outer, Solver(name='g4') as inner:
        for v in range(n):
            inner.add_clause([x(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                inner.add_clause([-x(v,a),-x(v,b)])
            for S in combinations(range(4),min(3,len(N[v]))-1):
                inner.add_clause([-g(v)]+[x(w,c) for w in N[v] for c in range(4) if c not in S])
            outer.add_clause([u(v)]+[1+i for i in I[v]])
            for i in I[v]: outer.add_clause([-u(v),-(1+i)])
        inner.add_clause([x(0,0)])
        for i,f in enumerate(F):
            for a,b in combinations(f,2):
                for c in range(4): inner.add_clause([-r(i),-x(a,c),-x(b,c)])
        R = [r(i) for i in range(m)]
        G = [g(v) for v in range(n)]
        while outer.solve():
            model = {t for t in outer.get_model() if t>0}
            M = [i for i in range(m) if i+1 in model]
            U = [v for v in range(n) if u(v) in model]
            assert set(U) == set(range(n))-{v for i in M for v in F[i]}
            selR,selG = [r(i) for i in M],[g(v) for v in U]
            tests = ([R+G] if rounds==0 else []) + [R+selG,selR+G,selR+selG]
            if not any(inner.solve(assumptions=t) for t in tests):
                return rounds,M
            pos = {t for t in inner.get_model() if t>0}
            c = [next(k for k in range(4) if x(v,k) in pos) for v in range(n)]
            badF = [i for i,f in enumerate(F) if len({c[v] for v in f})<3]
            badV = [v for v in range(n) if len({c[w] for w in N[v]})<min(3,len(N[v]))]
            # Independently check this proposal on the expanded open neighborhoods.
            A = [set(q) for q in N]
            C = c.copy()
            for i in M:
                f = F[i]
                S = {c[v] for v in f}
                assert len(S)==3
                for v in f: A[v].add(len(C))
                A.append(set(f))
                C.append(next(iter(set(range(4))-S)))
            assert all(len({C[w] for w in q})>=min(len(q),3) for q in A)
            clause = [1+i for i in badF]+[u(v) for v in badV]
            assert all(t not in model for t in clause)
            outer.add_clause(clause)
            rounds += 1
    return rounds,None

K4 = [((0,1,2),(1,0,3),(2,0,3),(2,1,3))]
K4 = [((0,1,2),(1,0,3),(0,2,3),(2,1,3))]

def run(P):
    hist = Counter()
    marks = total = 0
    hardest = None
    for F in P:
        for B,T in disks(F):
            k,M = cover(B,T)
            if M is not None:
                print("CANDIDATE",B,T,M,flush=True)
                return False
            hist[k] += 1
            marks += 1<<len(T)
            total += 1
            if hardest is None or k>hardest[0]: hardest=(k,B,T)
    print("parents",len(P),"disks",total,"markings",marks,"one-witness",hist[1],
          "witnesses total",sum(k*v for k,v in hist.items()),"max",max(hist,default=0),flush=True)
    if hardest: print("hardest",hardest,flush=True)
    return True
'''
(work/"study.py").write_text(src)
sys.path.insert(0,str(work))
from study import *
P = K4
for n,count in enumerate((1,1,2,5,14,50,233),4):
    if n>4: P=gen(P)
    assert len(P)==count,(n,len(P))
    with (work/f"P{n}.pk").open("wb") as file: pickle.dump(P,file)
    print("sphere order",n,flush=True)
    if not run(P): break
```
