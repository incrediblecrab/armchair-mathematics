```python
from itertools import combinations
from collections import Counter
import time
from pysat.solvers import Solver

tic=time.monotonic()
def cycle3(a,b,c): return min((a,b,c),(b,c,a),(c,a,b))
def rotations(F):
    R=[{} for _ in range(max(max(t) for t in F)+1)]
    for a,b,c in F:
        R[a][b]=c;R[b][c]=a;R[c][a]=b
    return R
def embeddings(F,root=None):
    R=rotations(F); n=len(R)
    inv=[{b:a for a,b in ns.items()} for ns in R]
    prof=[(len(ns),tuple(sorted(len(R[j]) for j in ns))) for ns in R]
    roots=list(root) if root is not None else list(range(n))
    roots=[v for v in roots if prof[v]==min(prof[i] for i in roots)]
    dirs=[(i,j) for i in roots for j in R[i] if root is None or j in root]
    m=min(prof[j] for i,j in dirs)
    best=None
    for i,j in dirs:
        if prof[j]!=m:continue
        for rot in (R,inv):
            q=[i]; num={i:0}; first={i:j}; s=[]
            for v in q:
                a=u=first[v];s.append(len(rot[v]))
                while True:
                    if u not in num:num[u]=len(q);q.append(u);first[u]=v
                    s.append(num[u]);u=rot[v][u]
                    if u==a:break
            key=bytes(s)
            if root is not None:key+=bytes(sorted(num[v] for v in root))
            if best is None or key<best:best=key
    return best

def shells():
    # Vertex splits of the octahedron, splitting into arcs of >=2 edges.
    # No classification theorem is needed for the claim on the generated set.
    F={(0,2,3),(0,3,4),(0,4,5),(0,5,2),
       (1,3,2),(1,4,3),(1,5,4),(1,2,5)}
    old=[frozenset(cycle3(*t) for t in F)]
    for n in range(6,16):
        yield n,old
        if n==15:return
        new={}
        for F in old:
            R=rotations(F)
            for x in range(n):
                r=[min(R[x])]
                while len(r)<len(R[x]):r.append(R[x][r[-1]])
                for i,j in combinations(range(len(r)),2):
                    if not 2<=j-i<=len(r)-2:continue
                    a,b=r[i],r[j];H=set(F)
                    for h in range(i,j):
                        H.remove(cycle3(x,r[h],r[h+1]));H.add(cycle3(n,r[h],r[h+1]))
                    H.add(cycle3(x,a,n));H.add(cycle3(x,n,b))
                    key=embeddings(H)
                    if key not in new:new[key]=frozenset(H)
        old=[new[k] for k in sorted(new)]

def verify(F,root,guard):
    n=max(max(t) for t in F)+1
    nb=[set() for _ in range(n)]
    for t in F:
        for i,j in combinations(t,2):nb[i].add(j);nb[j].add(i)
    for t in guard:
        z=len(nb);nb.append(set(t))
        for i in t:nb[i].add(z)
    with Solver(name='m22') as S:
        X=lambda v,c:4*v+c+1
        for v,ns in enumerate(nb):
            S.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):S.add_clause([-X(v,a),-X(v,b)])
            for omit in combinations(range(4),min(3,len(ns))-1):
                S.add_clause([X(u,c) for u in ns for c in range(4) if c not in omit])
        bare=S.solve()
        # A negative here is a boundary-table failure, not a counterexample.
        for i,c in zip(root,range(3)):S.add_clause([X(i,c)])
        return bare,S.solve()

def certificates(F):
    ts=tuple(sorted(tuple(sorted(t)) for t in F))
    nb=[set(r) for r in rotations(F)]
    n=len(nb);m=len(ts)
    sg=[3*n+1+v for v in range(n)];tg=[4*n+1+i for i in range(m)]
    cs=[]
    def bit(v,q):return 3*v+q+1
    def gate(ns,on):
        for q in range(3):
            a=[bit(v,q) for v in ns]
            cs.append([-on]+a);cs.append([-on]+[-x for x in a])
    for v in range(n):
        a,b,c=(bit(v,j) for j in range(3))
        cs.extend(((a,b,-c),(-a,-b,-c),(a,-b,c),(-a,b,c)));gate(nb[v],sg[v])
    for t,g in zip(ts,tg):gate(t,g)
    with Solver(name="g3",bootstrap_with=cs) as S:
        if S.solve(assumptions=sg+tg):return m,0,1,None
        # A root may not receive any exterior help. Demand that its three
        # colors be distinct; every vertex not hit by a first insertion must
        # pass on its ORIGINAL neighborhood, including each such root corner.
        roots={}
        for i,t in enumerate(ts):roots.setdefault(embeddings(F,t),i)
        nwords=0
        for i in roots.values():
            with Solver(name='m22') as M:
                M.add_clause([-(i+1)])
                for v in range(n):
                    u=m+v+1;gs=[h+1 for h,t in enumerate(ts) if v in t]
                    for x in gs:M.add_clause([-u,-x])
                    M.add_clause([u]+gs)
                while M.solve():
                    mod=set(M.get_model());on=[h for h in range(m) if h+1 in mod]
                    untouched=[v for v in range(n) if m+1+v in mod]
                    req=[tg[i]]+[tg[h] for h in on]+[sg[v] for v in untouched]
                    if not S.solve(assumptions=req):
                        bad=tuple(ts[h] for h in on)
                        assert verify(F,ts[i],bad)==(True,False)
                        return m,len(roots),nwords,(ts[i],ts,bad)
                    def word():
                        model=set(S.get_model())
                        return tuple(int(bit(v,0) in model)+2*int(bit(v,1) in model) for v in range(n))
                    def flags(w):
                        return [h for h,t in enumerate(ts) if len({w[v] for v in t})==3],[
                            v for v,ns in enumerate(nb) if len({w[u] for u in ns})>=3]
                    w=word();good,ok=flags(w)
                    locked={tg[h] for h in good}|{sg[v] for v in ok}
                    for x in tg+sg:
                        if x not in locked and S.solve(assumptions=list(locked)+[x]):
                            w=word();good,ok=flags(w)
                            locked.update(tg[h] for h in good);locked.update(sg[v] for v in ok)
                    assert i in good and set(on)<=set(good) and set(untouched)<=set(ok)
                    M.add_clause([h+1 for h in range(m) if h not in good]+
                                 [m+1+v for v in range(n) if v not in ok])
                    nwords+=1
        return m,len(roots),nwords,None

# The closure experiment concerns the TRIANGULAR slots of the same four-hole
# marked core. If every rooted shell passes for every guard mask, a nonempty
# recursive substitution using these shells dominates the single face guard:
# its rainbow boundary extends with all three corners satisfied inside it.
# Thus those five slots may have unbounded order independently.
tet=frozenset({(0,1,2),(0,3,1),(0,2,3),(1,3,2)})
assert certificates(tet)[-1] is None
print("tetrahedral shell passed",flush=True)
for n,Fs in shells():
    stats=Counter();hard=None;first=None
    for j,F in enumerate(Fs):
        m,roots,nwords,bad=certificates(F)
        stats['sphere shells']+=1
        stats['root choices (face multiplicity)']+=m
        if bad:
            first=bad
            print("ROOT PROFILE FAILS, not an unrestricted zero: outer triangle, sphere triangles, guards",
                  first,"unrestricted satisfiable, rainbow fixed root unsatisfiable",flush=True)
            break
        stats['root/guard specifications certified']+=m*(1<<(m-1))
        stats['uniform proper valid shells']+=not roots
        stats['nonuniform rooted isomorphism classes']+=roots
        if hard is None or nwords>hard[0]:hard=(nwords,tuple(sorted(F)))
        if time.monotonic()-tic>240:break
    print("order",n,"generated",len(Fs),"counts",dict(stats),
          "max words for all tested root orbits of one shell",hard[0] if hard else None,
          "elapsed",round(time.monotonic()-tic,2),flush=True)
    if first or time.monotonic()-tic>217:break
```
