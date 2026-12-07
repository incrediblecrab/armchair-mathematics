```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

def make(n,k):
    V=range(n)
    E=list(combinations(V,2))
    X={e:i for i,e in enumerate(E,1)}
    C=[[-X[e] for e in combinations(S,2)] for S in combinations(V,k)]
    for a,b,c,d,e,f in combinations(V,6):
        C.append([X[u] for u in ((a,f),(b,f),(b,e),(c,e),(c,d))])
    return E,X,C

E0,I0,C0=make(12,3)
templates=[]
with Solver(name='cadical195', bootstrap_with=C0) as s:
    while s.solve():
        m=s.get_model()[:66]
        templates.append(tuple(v>0 for v in m))
        s.add_clause([-v for v in m])
templates.sort()
assert len(templates)==301

def recount(n,k,red):
    path=(0,5,1,4,2,3)
    K=sum(all(e in red for e in combinations(T,2)) for T in combinations(range(n),k))
    P=sum(all(tuple(sorted((T[i],T[j]))) not in red for i,j in zip(path,path[1:]))
          for T in combinations(range(n),6))
    return K,P

A=templates[0]
R24={e for e in combinations(range(24),2)
     if e[0]//12!=e[1]//12 or A[I0[e[0]%12,e[1]%12]-1]}
print("independent 24 witness: use red join of identical 12 templates, inner mask",
      hex(sum(1<<i for i,b in enumerate(A) if b)),
      "red edges",len(R24),"ordered counts",recount(24,5,R24),flush=True)

# Search for a witness AGAINST the proposed upper bound: fix only that
# deleting vertex p leaves two consecutive internally triangle-free blocks.
# All edges between blocks and all edges at p remain free.
E,X,C=make(25,5)
for p in (12,0,24,6,18,1,23,11,13,3,21,9,15,2,22,4,20,5,19,7,17,8,16,10,14):
    L=[u for u in range(25) if u!=p]
    F=list(C)
    nv=len(E)
    for block in (L[:12],L[12:]):
        ids=[X[block[u],block[v]] for u,v in E0]
        tags=list(range(nv+1,nv+len(templates)+1))
        nv+=len(tags)
        F.append(tags)
        for tag,T in zip(tags,templates):
            F.extend([[-tag,lit if b else -lit] for lit,b in zip(ids,T)])
        for i,lit in enumerate(ids):
            for val in (False,True):
                allowed=[t for t,T in zip(tags,templates) if T[i]==val]
                F.append([(-lit if val else lit)]+allowed)
    start=monotonic()
    with Solver(name='cadical195', bootstrap_with=F) as s:
        s.conf_budget(35000)
        ans=s.solve_limited()
        print("insertion",p,"two triangle-free blocks, status",ans,
              "seconds",round(monotonic()-start,2),flush=True)
        if ans:
            m=set(s.get_model())
            red={e for e in E if X[e] in m}
            print("25 mask",hex(sum(1<<i for i,e in enumerate(E) if e in red)),
                  "counts",recount(25,5,red),flush=True)
            break
```
