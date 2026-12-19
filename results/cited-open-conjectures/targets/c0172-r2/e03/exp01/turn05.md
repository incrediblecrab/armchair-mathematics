```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22
import time, json

start = time.monotonic()
def make(lengths, octants, wheel):
    # A sector is a boundary path coned to a_i. Consecutive sectors
    # share b_i, with gateway triangle (b_i,a_{i-1},a_i).
    k = len(lengths)
    L = sum(lengths)
    a = list(range(L,L+k))
    n = L+k
    f = []
    gateway = []
    p = 0
    for i,m in enumerate(lengths):
        f.extend((a[i],(p+j)%L,(p+j+1)%L) for j in range(m))
        t = (p,a[i-1],a[i])
        if i not in octants:
            f.append(t)
            gateway.append([len(f)-1])
        else:
            # Opposite pairs in K_{2,2,2}: (t[j],n+j).
            # Glue the sphere minus t into this gateway.
            g = []
            for s in range(1,8):
                g.append(len(f))
                f.append(tuple(n+j if s>>j&1 else t[j] for j in range(3)))
            n += 3
            gateway.append(g)
        p += m
    if wheel:
        f.extend((n,a[i-1],a[i]) for i in range(k))
        n += 1
    else:
        f.extend((a[0],a[i],a[i+1]) for i in range(1,k-1))
    o = list(range(L))
    # Independently recover the sphere embedding after coning the outer rim.
    sphere = f+[(n,o[i-1],o[i]) for i in range(L)]
    G = nx.Graph()
    for t in sphere: G.add_edges_from(combinations(t,2))
    assert len(G)==n+1 and G.number_of_edges()==3*(n+1)-6
    ok,emb = nx.check_planarity(G)
    assert ok
    seen = set(); actual = []
    for u in G:
        for v in G[u]:
            if (u,v) not in seen:
                actual.append(tuple(sorted(emb.traverse_face(u,v,seen))))
    assert sorted(actual)==sorted(tuple(sorted(t)) for t in sphere)
    R = [tuple(emb.neighbors_cw_order(v)) for v in range(n+1)]
    D = [tuple(w for w in R[v] if w!=n) for v in range(n)]
    assert len(f)==2*n-2-L
    for i,m in enumerate(lengths):
        p = sum(lengths[:i])
        assert all(len(D[(p+j)%L])==3 for j in range(1,m))
    def code(v,sign):
        ix = {n:0}
        q = [(n,v)]
        out = []
        for u,w in q:
            row=R[u]
            j=row.index(w)
            out.append(len(row))
            for z in range(len(row)):
                y=row[(j+sign*z)%len(row)]
                if y not in ix: ix[y]=len(q); q.append((y,u))
                out.append(ix[y])
        return bytes(out)
    key=min(code(v,s) for v in R[n] for s in (1,-1))
    return key,D,f,o,gateway

def search(D,F,o,gate,tag,limit):
    n=len(D); h=len(F)
    X=lambda v,k:4*v+k+1
    P=[4*n+v+1 for v in range(n)]
    Q=[5*n+j+1 for j in range(h)]
    U=[h+v+1 for v in range(n)]
    inc=[[j for j,t in enumerate(F) if v in t] for v in range(n)]
    C=[[X(0,0)]]; A=[]
    for v,row in enumerate(D):
        C.append([X(v,k) for k in range(4)])
        C.extend([-X(v,k),-X(v,l)] for k,l in combinations(range(4),2))
        for s in combinations(range(4),min(3,len(row))-1):
            C.append([-P[v]]+[X(w,k) for w in row for k in range(4) if k not in s])
        A.append([U[v]]+[j+1 for j in inc[v]])
        A.extend([-U[v],-j-1] for j in inc[v])
    for j,t in enumerate(F):
        for v,w in combinations(t,2):
            C.extend([-Q[j],-X(v,k),-X(w,k)] for k in range(4))
    end=time.monotonic()+limit
    with Minisat22(bootstrap_with=C) as col, Minisat22(bootstrap_with=A) as mark:
        col.set_phases(P+Q)
        mark.set_phases(U+[-j-1 for j in range(h)])
        def read():
            model=set(col.get_model())
            c=[next(k for k in range(4) if X(v,k) in model) for v in range(n)]
            p={P[v] for v,row in enumerate(D) if len({c[w] for w in row})>=min(3,len(row))}
            q={Q[j] for j,t in enumerate(F) if len({c[w] for w in t})==3}
            return c,p|q
        def verify(M,c):
            colors=c[:]; N=[list(row) for row in D]
            for j in M:
                t=F[j]; s={c[w] for w in t}
                assert len(s)==3
                g=len(N); N.append(list(t)); colors.append(6-sum(s))
                for w in t: N[w].append(g)
            assert all(len({colors[w] for w in row})>=min(3,len(row)) for row in N)
        stages=Counter()
        # First proposal leaves all the degree-three boundary runs
        # untouched but fully marks alternating gateway patches.
        preset={j for i,g in enumerate(gate) if i%2==0 for j in g}
        steps=0
        while True:
            if time.monotonic()>end: return False,steps,stages
            if steps==0:
                assert mark.solve(assumptions=[j+1 if j in preset else -j-1 for j in range(h)])
            elif not mark.solve():
                return True,steps,stages
            model=set(mark.get_model())
            M=[j for j in range(h) if j+1 in model]
            cp=[p for p,u in zip(P,U) if u in model]
            cq=[Q[j] for j in M]
            choices=[("all",P+Q)] if not steps else []
            choices += [("rainbow-core",cp+Q),("base-valid",P+cq),("mixed-only",cp+cq)]
            tried=set()
            for mode,ass in choices:
                ck=tuple(ass)
                if ck not in tried and col.solve(assumptions=ass): break
                tried.add(ck)
            else:
                print("CANDIDATE",json.dumps(dict(tag=tag,rotation=D,outer=o,marked=[F[j] for j in M])),flush=True)
                raise SystemExit
            c,good=read()
            # Broaden the block monotonically: keep every already
            # satisfied predicate, and attempt each unsatisfied one.
            for lit in Q+P:
                if lit not in good and col.solve(assumptions=sorted(good)+[lit]):
                    c,new=read()
                    assert good|{lit} <= new
                    good=new
            verify(M,c)
            block=[u for p,u in zip(P,U) if p not in good]+[j+1 for j,q in enumerate(Q) if q not in good]
            assert not any(b in model for b in block)
            mark.add_clause(block); steps+=1; stages[mode]+=1

jobs=[]
# All three-sector length multisets, with three disjoint octahedron
# interiors behind separating triangles. Reflection is allowed.
for lengths in combinations_with_replacement((3,4,5),3):
    jobs.append(("three",lengths,(0,1,2),False))
# Larger cycles vary the number and spacing of interacting branches,
# as well as triangulating or coning the inner polygon.
for k in (4,5,6):
    for wheel in (False,True):
        for lens in ((3,)*k, tuple(3+i%3 for i in range(k)), (5,)*k):
            for octs in ((0,1,2),tuple(sorted({0,k//2,k-1})),tuple(range(k))):
                jobs.append(("larger",lens,octs,wheel))
seen=set(); stats={}; hard={}; partial=[]
for group,lens,octs,wheel in jobs:
    if time.monotonic()-start>252: break
    key,D,F,o,g=make(lens,octs,wheel)
    if key in seen: continue
    seen.add(key)
    tag=(lens,octs,wheel)
    ok,steps,st=search(D,F,o,g,tag,min(14 if group=="three" else 4,260-(time.monotonic()-start)))
    if not ok:
        partial.append((tag,steps))
        continue
    s=stats.setdefault(group,Counter())
    s["disks"]+=1; s["markings"]+=1<<len(F); s["witnesses"]+=steps
    s["mixed-only proposals"]+=st["mixed-only"]
    s["max core order"]=max(s["max core order"],len(D))
    s["min core order"]=min(s.get("min core order",len(D)),len(D))
    s["max bounded faces"]=max(s["max bounded faces"],len(F))
    if group not in hard or steps>hard[group][0]: hard[group]=(steps,tag,dict(st))
    if group=="three":
        print("COMPLETE",tag,"core",len(D),"faces",len(F),"witnesses",steps,"stages",dict(st),flush=True)
print("COMPLETE TOTALS",{g:dict(v) for g,v in stats.items()},"max witness disks",hard,
      "partial disks",len(partial),"first three partial",partial[:3],
      "seconds",round(time.monotonic()-start,2),flush=True)
```
