```python
from pathlib import Path
import json, time
from collections import Counter

work = Path("/tmp/splitroot-fjnvkqn9")
src = r'''
from itertools import combinations
from pysat.solvers import Cadical195

def make(parent):
    A, B, T = range(5), range(5,10), range(10,13)
    roots = [x for x,p in enumerate(parent) if p < 0]
    ar = [x for x in roots if x < 5]
    br = [x for x in roots if x >= 5]
    children = [[x for x,p in enumerate(parent) if p==v] for v in range(10)]
    def size(v):
        return 1+sum(map(size,children[v]))
    def root(v):
        return v if parent[v]<0 else root(parent[v])
    clauses = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(ls):
        if 1 not in ls:
            clauses.append([i for i in ls if i != -1])
    def atmost(ls,k):
        if k<0:
            add([])
        elif k<len(ls):
            for c in combinations(ls,k+1):
                add([-i for i in c])
    def atleast(ls,k):
        atmost([-i for i in ls],len(ls)-k)
    def exact(ls,k):
        atmost(ls,k)
        atleast(ls,k)
    def flag(ls):
        f=var()
        add([-f]+ls)
        for l in ls:
            add([-l,f])
        return f

    d={}
    for x,p in enumerate(parent):
        if p>=0:
            d[(x,p) if x>=5 else (p,x)]=1
    for group in (A,B):
        for x in group:
            for y in group:
                if x!=y:
                    d[x,y]=var()
    for x in A:
        for y in B:
            d[x,y]=var()
    for j,x in enumerate(br):
        d[x,10+j]=1
    freeT=list(T)[len(br):]
    for t in freeT:
        for x in A:
            d[x,t]=var()
        exact([d[x,t] for x in A],1)
    for t,u in combinations(freeT,2):
        for x in A:
            for y in A:
                if x>=y:
                    add([-d[x,t],-d[y,u]])
    for t in T:
        for y in ar+list(B):
            d[t,y]=var()
        exact([d[t,y] for y in ar+list(B)],1)
    for y in ar:
        exact([d[t,y] for t in T],1)
    for t in T:
        for u in T:
            if t!=u:
                d[t,u]=1
    core={(x,y):l for (x,y),l in d.items() if x<10 and y<10}
    for x in br:
        core[x,10]=1
    for y in ar:
        core[10,y]=1
    for x in A:
        mt=[d[x,y] for y in B]
        pt=[d[x,t] for t in freeT]
        atmost(mt,1)
        atmost(pt,1)
        core[x,10]=flag(pt)
        exact([d[x,y] for y in A if x!=y]+[flag(mt),core[x,10]],3)
        exact([d[y,x] for y in A if x!=y],3-len(children[x]))
    matchrows=[flag([d[x,y] for y in B]) for x in A]
    exact(matchrows,2)
    for y in B:
        mt=[d[x,y] for x in A]
        pt=[d[t,y] for t in T]
        atmost(mt,1)
        atmost(pt,1)
        core[10,y]=flag(pt)
        exact([d[x,y] for x in B if x!=y]+[flag(mt),core[10,y]],3)
        exact([d[y,x] for x in B if x!=y],3-len(children[y]))

    # Necessary core connectivity cuts for the two low-degree classes.
    for group,rev in ((A,False),(B,True)):
        for n in range(2,6):
            for ft in combinations(group,n):
                F=set(ft)
                ext=set(range(11))-F
                for st in combinations(ext,2):
                    W=ext.difference(st)
                    add([core.get((y,x) if rev else (x,y),-1)
                         for x in F for y in W])

    # The small shore for a child x is private and contains x:
    # outgoing cut if x is B, incoming cut if x is A. In the full graph
    # every opposite shore includes the same outside-copy private vertices.
    F={}; S={}
    for x,p in enumerate(parent):
        if p<0:
            continue
        f=F[x]=[var() for _ in range(10)]
        s=S[x]=[var() for _ in range(13)]
        add([f[x]]); add([-f[p]]); add([-s[p]])
        for i in range(10):
            add([-f[i],-s[i]])
        atmost(s,2)
        lo=1+size(x)
        hi=lo+7-size(root(x))
        atleast(f,lo)
        atmost(f,hi)
        for (u,v),l in d.items():
            a,b=(u,v) if x>=5 else (v,u)
            if a>=10 or (a,b)==(x,p):
                continue
            add([-f[a],-l,s[b]]+([f[b]] if b<10 else []))
    for p,ch in enumerate(children):
        for x,y in combinations(ch,2):
            for i in range(10):
                add([-F[x][i],-F[y][i]])
        if p in F:
            for x in ch:
                for i in range(10):
                    add([-F[x][i],F[p][i],S[p][i]])
    return Cadical195(bootstrap_with=clauses),core,d

def badcuts(n,edges):
    rows=[0]*n
    for x,y in edges:
        rows[x]|=1<<y
    cuts=set()
    allv=(1<<n)-1
    for k in (0,1,2):
        for st in combinations(range(n),k):
            alive=allv ^ sum(1<<i for i in st)
            for x in range(n):
                if not (alive>>x)&1:
                    continue
                seen=todo=1<<x
                while todo:
                    lo=todo&-todo
                    todo-=lo
                    new=rows[lo.bit_length()-1]&alive&~seen
                    seen|=new
                    todo|=new
                if seen!=alive:
                    cuts.add((seen,alive^seen))
    return cuts

def run(parent,budget,maxrounds=30):
    solver,core,d=make(parent)
    with solver:
        for rnd in range(maxrounds):
            solver.conf_budget(budget)
            ok=solver.solve_limited()
            if ok is None:
                return "budget",rnd,None
            if not ok:
                return "UNSAT",rnd,None
            pos=set(v for v in solver.get_model() if v>0)
            bad=set()
            for n,arc in ((11,core),(13,d)):
                edges=[e for e,l in arc.items() if l in pos]
                for U,W in badcuts(n,edges):
                    cl=frozenset(l for (x,y),l in arc.items()
                                 if (U>>x)&1 and (W>>y)&1)
                    assert 1 not in cl
                    bad.add(cl)
            if not bad:
                return "PASS",rnd,[e for e,l in d.items() if l in pos]
            for cl in bad:
                solver.add_clause(list(cl))
        return "roundlimit",maxrounds,None
'''
(work/"split.py").write_text(src)
ns={}
exec(src,ns)
cases=json.loads((work/"cases.json").read_text())
start=time.monotonic()
results={}
counts=Counter()
for i,p in enumerate(cases):
    if time.monotonic()-start>225:
        break
    status,r,edges=ns["run"](p,1200)
    counts[status]+=1
    results[i]=[status,r]
    if edges is not None:
        (work/"pass.json").write_text(json.dumps([i,p,edges]))
        print("PASS",i,p,edges,flush=True)
        break
    if (i+1)%100==0:
        print("processed",i+1,dict(counts),round(time.monotonic()-start,1),flush=True)
(work/"results1.json").write_text(json.dumps(results))
print("exact split SAT screen, 1200 conflicts per solve:",dict(counts),
      "of",len(cases),"lazy connectivity rounds",dict(Counter(r for _,r in results.values())),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
