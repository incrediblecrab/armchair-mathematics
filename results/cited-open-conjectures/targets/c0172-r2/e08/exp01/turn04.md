```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import reduce
from operator import and_
from pysat.solvers import Solver

k=8
F1=((0,1,9),(0,8,9),(1,2,6),(1,6,7),(1,7,9),(2,3,6),(3,4,5),(3,5,6),(7,8,9))
F2=((0,1,12),(1,2,3),(1,3,11),(1,11,12),(3,4,7),(3,7,11),(4,5,6),(4,6,7),(7,8,11),(8,9,11),(9,10,11))
m1,m2=253,2038
def edges(F):
    return {tuple(sorted(e)) for f in F for e in combinations(f,2)}
def neighborhoods(n,E):
    return [tuple(sorted(y if v==x else x for x,y in E if v in (x,y))) for v in range(n)]
def cnf(n,N,active,rainbow=()):
    def var(v,c): return 4*v+c+1
    C=[]
    for v in range(n):
        X=[var(v,c) for c in range(4)]
        C.append(X)
        C.extend([-x,-y] for x,y in combinations(X,2))
    for v in active:
        t=min(3,len(N[v]))
        if t:
            for S in combinations(range(4),t-1):
                C.append([var(u,c) for u in N[v] for c in range(4) if c not in S])
    for f in rainbow:
        for u,v in combinations(f,2):
            for c in range(4): C.append([-var(u,c),-var(v,c)])
    return C
def canon(w):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in w)
def project(n,C):
    found={}
    with Solver(name='g4',bootstrap_with=C) as s:
        while s.solve():
            model=set(s.get_model())
            a=tuple(next(c for c in range(4) if 4*v+c+1 in model) for v in range(n))
            w=canon(a[:k])
            assert w not in found
            found[w]=canon(a)
            for p in {tuple(p[c] for c in w) for p in permutations(range(4))}:
                s.add_clause([-(4*v+c+1) for v,c in enumerate(p)])
    return found
def marked(F,m): return [f for j,f in enumerate(F) if m>>j&1]
def language(n,F,m):
    T=marked(F,m)
    touched=set().union(*map(set,T))
    return project(n,cnf(n,neighborhoods(n,edges(F)),set(range(k,n))-touched,T)),touched
L,U=language(10,F1,m1)
R,V=language(13,F2,m2)
for rev in (0,1):
    remap=lambda x: ((k-1-x if rev else x) if x<k else 10+x-k)
    right=tuple(tuple(remap(x) for x in f) for f in F2)
    extra=(edges(F1)&edges(right))-{(x,x+1) for x in range(k-1)}
    ov=sorted(set(L)&{canon(w[::-1]) if rev else w for w in R})
    print("orientation",rev,"nonpath shared edges",extra,"seam coverage",
          sorted((U|{remap(x) for x in V})&set(range(k))),
          "language sizes and intersection",len(L),len(R),ov)
    if rev: continue
    assert not extra and len(ov)==1
    n=15
    core=F1+right
    T=marked(F1,m1)+marked(right,m2)
    diskfaces=list(core)
    for z,f in enumerate(T,n):
        diskfaces.remove(f)
        diskfaces.extend((u,v,z) for u,v in combinations(f,2))
    N=neighborhoods(n+len(T),edges(diskfaces))
    boundary=Counter(tuple(sorted(e)) for f in diskfaces for e in combinations(f,2))
    assert set(boundary.values())=={1,2} and len(N)-len(boundary)+len(diskfaces)==1
    # Independent unrestricted computation on the subdivided graph:
    # this CNF knows neither the marked-face shortcut nor any seam condition.
    C=cnf(len(N),N,range(len(N)))
    W=project(len(N),C)
    assert list(W)==ov
    a=W[ov[0]]
    print("final vertices, edges, bounded faces, outer edges, CNF clauses",
          len(N),len(boundary),len(diskfaces),sorted(e for e,d in boundary.items() if d==1),len(C))
    print("witness",a,"open counts",tuple(len({a[u] for u in q}) for q in N))
    # Count all labeled final colorings, using the now independently verified projection.
    N0=neighborhoods(n,edges(core))
    guardat=[[j for j,f in enumerate(T) if v in f] for v in range(n)]
    polys=Counter()
    for tail in product(range(4),repeat=n-k):
        a=ov[0]+tail
        if any(len({a[x] for x in f})<3 for f in T): continue
        bad=[]
        for v,q in enumerate(N0):
            s=sum(1<<c for c in {a[u] for u in q})
            if s.bit_count()<min(3,len(N[v])):
                if not guardat[v]: break
                assert s.bit_count()==2
                bad.append((s,tuple(guardat[v])))
        else: polys[tuple(bad)]+=1
    def guard_count(bad):
        # Exclude the event that *all* guards at a deficient corner
        # choose from its two already-seen colors.
        def visit(i,A):
            if i==len(bad):
                z=1
                for m in A: z*=m.bit_count()
                return z
            s,J=bad[i]
            B=A[:]
            for j in J: B[j]&=s
            return visit(i+1,A)-(visit(i+1,B) if all(B) else 0)
        return visit(0,[15]*len(T))
    total=sum(m*guard_count(b) for b,m in polys.items())
    print("extendible core colorings per canonical seam",sum(polys.values()),
          "guard-extended colorings per canonical seam",total,
          "all labeled final colorings",24*total)
```
