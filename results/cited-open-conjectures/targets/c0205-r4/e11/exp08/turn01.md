```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="digraph320-"))
src = r'''
from itertools import combinations
from collections import Counter
import networkx as nx
import random

V = tuple(range(20))
P, Q = V[:10], V[10:]
Slist = [()] + [(i,) for i in V] + list(combinations(V,2))
ALL = (1 << len(Slist)) - 1
alive = [sum(1 << i for i,s in enumerate(Slist) if v not in s) for v in V]
bag = [v//5 for v in V]

def template(t):
    if t == 'bag':
        L = {(5*b+i, 10+5*(b^(i==2))+i) for b in range(2) for i in range(3)}
        F = set()
    else:
        L = {(0,11),(0,12),(0,13),(1,10),(2,10),(3,10),(4,14)}
        F = {(11,6),(12,0),(16,1),(10,2)}
    I = {(u,v) for A in (P,Q) for u in A for v in A if u!=v}
    H = {(u,v) for u in Q for v in P}
    if t=='bag':
        I = {(u,v) for u,v in I if bag[u]==bag[v]}
    else:
        X,S,Y,T = {11,12,0},{13,15},{1,2,10},{3,5}
        def ok(u,v):
            if u in X and v not in X|S and (u,v)!=(11,6): return False
            if v in Y and u not in Y|T and (u,v)!=(16,1): return False
            return True
        assert all(ok(u,v) for u,v in L|F)
        I = {(u,v) for u,v in I if ok(u,v)}
        H = {(u,v) for u,v in H if ok(u,v) and ((u not in (11,12) and v not in (1,2)) or (u,v) in F)}
    return L,F,I,H

def forest(t,F,H,rng):
    A=set(F)
    part=[{i} for i in V]
    deg=[0]*20
    bd=[0]*4
    def add(u,v):
        C=part[u]|part[v]
        for x in C: part[x]=C
        deg[u]+=1; deg[v]+=1
        bd[bag[u]]+=1; bd[bag[v]]+=1
    for u,v in sorted(F): add(u,v)
    E=sorted(H-F); rng.shuffle(E)
    for u,v in E:
        if part[u] is part[v] or max(deg[u],deg[v])>=4: continue
        if t=='bag' and max(bd[bag[u]],bd[bag[v]])>=8: continue
        C=part[u]|part[v]
        if max(len(C.intersection(P)),len(C.intersection(Q)))>7: continue
        leaves=sum(deg[x]+(x==u or x==v)==1 for x in C)
        if len(C)+leaves>16: continue
        A.add((u,v)); add(u,v)
        if len(A)==(16 if t=='bag' else 17): return A
    return None

def complete(t,L,A,I,rng):
    E=set(A)|L
    for group in ([V[i:i+5] for i in range(0,20,5)] if t=='bag' else [P,Q]):
        rows={u: (3 if u in P else 4)-sum(x==u for x,y in E) for u in group}
        cols={v: (4 if v in P else 3)-sum(y==v for x,y in E) for v in group}
        if min(*rows.values(),*cols.values())<0 or sum(rows.values())!=sum(cols.values()): return
        G=nx.DiGraph()
        for u in group:
            G.add_edge(-1,u,capacity=rows[u])
            G.add_edge(u+20,-2,capacity=cols[u])
        opts=sorted((u,v) for u,v in I if u in rows and v in cols)
        rng.shuffle(opts)
        for u,v in opts: G.add_edge(u,20+v,capacity=1)
        val,f=nx.maximum_flow(G,-1,-2,flow_func=nx.algorithms.flow.edmonds_karp)
        if val!=sum(rows.values()): return
        E.update((u,v) for u,v in opts if f[u][20+v])
    assert len(E)==70 and all(sum(x==v for x,y in E)==3+(v>=10) and sum(y==v for x,y in E)==4-(v>=10) for v in V)
    return E

def adj(E):
    g=[[] for _ in V]
    for u,v in sorted(E): g[u].append(v)
    return g

def reach(g,root,scenarios,omit=None):
    R=[0]*20
    R[root]=scenarios & alive[root]
    todo=[root]; queued=1<<root
    while todo:
        u=todo.pop(); queued^=1<<u
        for v in g[u]:
            if (u,v)==omit: continue
            z=R[u]&alive[v]&~R[v]
            if z:
                R[v]|=z
                if not (queued>>v)&1: todo.append(v); queued|=1<<v
    return R

def evaluate(E,A):
    g=adj(E); rev=adj({(v,u) for u,v in E})
    unseen=ALL; bad=0
    for root in (0,1,2):
        test=unseen & alive[root]; unseen^=test
        for h in (g,rev):
            R=reach(h,root,test)
            for v in V: bad|=test&alive[v]&~R[v]
    assert unseen==0
    if bad: return 211-bad.bit_count(),{}
    W={}
    for u,v in sorted(A):
        R=reach(g,u,alive[u]&alive[v],(u,v))
        w=alive[u]&alive[v]&~R[v]
        if w:
            i=(w&-w).bit_length()-1
            X=tuple(z for z in V if (R[z]>>i)&1)
            S=Slist[i]
            assert {(x,y) for x,y in E if x in X and y not in X and y not in S}=={(u,v)}
            W[u,v]=(S,X)
    return 211,W

def sample(t,seed,tries):
    rng=random.Random(seed)
    L,F,I,H=template(t)
    count=Counter(); scores=Counter(); best=-1; bestE=None
    for i in range(tries):
        A=forest(t,F,H,rng)
        if A is None: count['forest_reject']+=1; continue
        E=complete(t,L,A,I,rng)
        if E is None: count['flow_reject']+=1; continue
        n,W=evaluate(E,A)
        if n!=211: count['disconnected']+=1; continue
        count['strong3']+=1; scores[len(W)]+=1
        if len(W)>best:
            best=len(W); bestE=sorted(E)
        if len(W)==len(A):
            print('COUNTEREXAMPLE',t,sorted(E),'HEAVY CUTS',W,flush=True)
            break
    print(t,dict(count),'heavy witnesses histogram',sorted(scores.items()),'best row masks',
          None if bestE is None else [sum(1<<v for x,v in bestE if x==u) for u in V],flush=True)

if __name__=='__main__':
    sample('bag',32016,1800)
    sample('star',32017,1800)
'''
(work/"experiment.py").write_text(src)
print("workspace",work,flush=True)
exec(compile(src,str(work/"experiment.py"),"exec"))
```
