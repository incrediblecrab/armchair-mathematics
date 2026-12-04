```python
from itertools import combinations
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

upper = [[12,14,15],[12,17,19],[13,22,23],[18,24],[21,27,29],[19,31],
         [16,24,27],[25,30,35],[23,28,37],[26,39,40],[34,37],[32,36,41],
         [13],[17],[16,24],[16,27],[],[22],[20],[20,22],[25],[23,28],
         [],[],[33],[26],[35],[],[29],[37],[32,36],[38],[38],[34,39],
         [],[],[],[38],[],[41],[41],[]]
G=nx.Graph()
G.add_nodes_from(range(42))
E=[(v,u) for v,ns in enumerate(upper) for u in ns]
G.add_edges_from(E)
w=[2,1,2,2,2,2,1,2,1,2,2,2,2,1,1,1,1,1,2,2,2,1,1,2,2,2,2,2,1,1,2,2,2,2,2,0,0,2,2,2,0,2]
C=[]
def walk(s,path):
    v=path[-1]
    if len(path)==9:
        if path[1]<v and G.has_edge(v,s):C.append(tuple(path))
        return
    for u in G[v]:
        if u>s and w[u] and u not in path:walk(s,path+[u])
for s in G:
    if w[s]:walk(s,[s])
assert len(C)==8
print("Positive-support 9-cycles:",sorted(C))

# Use every neighbor bipartition, including those available only after
# re-embedding. Contracting other split paths shows that a split that
# is nonplanar by itself cannot be part of any planar simultaneous lift.
def splitgraph(splits):
    H=G.copy()
    port={(v,u):v for v in G for u in G[v]}
    for v,B in splits:
        m=len(H);R=m+1
        H.add_edges_from([(v,m),(m,R)])
        for u in B:
            x=port[u,v]
            H.remove_edge(v,x);H.add_edge(R,x);port[v,u]=R
    return H

ops=[]
def add(op,c,pred,tag):
    b=sum(1<<j for j,T in enumerate(C) if pred(T))
    if b:ops.append((op,c,b,tag))
for u,v in E:
    add(("edge",u,v),min(w[u],w[v]),
        lambda T:any({T[j-1],T[j]}=={u,v} for j in range(9)),0)
for v in G:
    ns=sorted(G[v])
    for n in range(2,len(ns)-1):
        for B in combinations(ns,n):
            if ns[0] not in B:continue
            ok=nx.check_planarity(splitgraph([(v,B)]))[0]
            print("abstract split",v,B,"individually planar",ok)
            if ok:
                def crosses(T):
                    if v not in T:return False
                    j=T.index(v)
                    return (T[j-1] in B)!=(T[(j+1)%9] in B)
                add(("split",v,B),w[v],crosses,1<<v)
assert all(c>0 for _,c,_,_ in ops)
U=(1<<len(C))-1
def cover(r,budget,used,chosen):
    if not r:
        splits=[(op[1],op[2]) for op,*_ in (ops[j] for j in chosen) if op[0]=="split"]
        return chosen if nx.check_planarity(splitgraph(splits))[0] else None
    cols=[[j for j,(_,c,m,t) in enumerate(ops) if (m>>i)&1 and c<=budget and not(t&used)]
          for i in range(len(C)) if (r>>i)&1]
    for j in min(cols,key=len):
        _,c,m,t=ops[j]
        ans=cover(r&~m,budget-c,used|t,chosen+(j,))
        if ans is not None:return ans
    return None

for cost in range(9):
    sol=cover(U,cost,0,())
    if sol is not None:
        print("minimum jointly planar cost, any embedding:",cost,[ops[j][0] for j in sol],flush=True)
        break
else:raise AssertionError

# Check an upper coloring from the definition for the concrete cost-eight lift.
H=G.copy()
free=[(u,v) for u,v in E if min(w[u],w[v])==0]
for u,v in free+[(0,12),(7,25),(24,33),(37,38)]:
    p=len(H);H.remove_edge(u,v);H.add_edges_from([(u,p),(p,p+1),(p+1,v)])
assert len(H)==62 and nx.check_planarity(H)[0]
def var(v,i):return 9*v+i+1
u,v=next(iter(H.edges()))
with Solver(name="glucose4") as S:
    for x in H:
        S.add_clause([var(x,i) for i in range(9)])
        for i,j in combinations(range(9),2):S.add_clause([-var(x,i),-var(x,j)])
    for a,b in H.edges():
        for i in range(9):S.add_clause([-var(a,i),var(b,(i+1)%9),var(b,(i-1)%9)])
    S.add_clause([var(u,0)]);S.add_clause([var(v,1)])
    maps=S.solve()
    if maps:
        M=set(S.get_model())
        f=[next(i for i in range(9) if var(x,i) in M) for x in H]
        assert all((f[a]-f[b])%9 in (1,8) for a,b in H.edges())
        print("cost-eight lift C9 labels in vertex order:",f,flush=True)
    else:print("cost-eight lift has no C9 map",flush=True)
if not maps:
    with Solver(name="glucose4") as S:
        for x in H:
            for J in combinations(range(9),6):S.add_clause([var(x,j) for j in J])
            for J in combinations(range(9),5):S.add_clause([-var(x,j) for j in J])
        for a,b in H.edges():
            for i in range(9):S.add_clause([-var(a,i),-var(b,i)])
        for i in range(4):S.add_clause([var(u,i)]);S.add_clause([var(v,i+4)])
        S.conf_budget(300000)
        ok=S.solve_limited()
        print("direct (9:4)-coloring:",ok)
        if ok:
            M=set(S.get_model())
            f=[sum(1<<i for i in range(9) if var(x,i) in M) for x in H]
            assert all(i.bit_count()==4 for i in f) and all(not f[a]&f[b] for a,b in H.edges())
            print("four-set bitmasks in vertex order:",f)
```
