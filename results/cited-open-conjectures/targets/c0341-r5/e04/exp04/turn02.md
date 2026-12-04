```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx

E = [(0,12),(0,14),(0,15),(1,12),(1,17),(1,19),(2,13),(2,22),(2,23),(3,18),(3,24),(4,21),(4,27),(4,29),(5,19),(5,31),(6,16),(6,24),(6,27),(7,25),(7,30),(7,35),(8,23),(8,28),(8,37),(9,26),(9,39),(9,40),(10,34),(10,37),(11,32),(11,36),(11,41),(12,13),(13,17),(14,16),(14,24),(15,16),(15,27),(17,22),(18,20),(19,20),(19,22),(20,25),(21,23),(21,28),(24,33),(25,26),(26,35),(28,29),(29,37),(30,32),(30,36),(31,38),(32,38),(33,34),(33,39),(37,38),(39,41),(40,41)]
w = [2,1,2,2,2,2,1,2,1,2,2,2,2,1,1,1,1,1,2,2,2,1,1,2,2,2,2,2,1,1,2,2,2,2,2,0,0,2,2,2,0,2]
G=nx.Graph()
G.add_nodes_from(range(42)); G.add_edges_from(E)
old=[(0,1),(0,2),(0,3),(0,4),(0,6),(1,2),(1,3),(1,5),(1,7),(2,4),(2,5),(2,8),(3,6),(3,7),(3,9),(4,6),(4,8),(4,10),(5,7),(5,8),(5,11),(6,9),(6,10),(7,9),(7,11),(8,10),(8,11),(9,10),(9,11),(10,11)]
mid={e:i+12 for i,e in enumerate(old)}
mesh=nx.Graph()
for (u,v),m in mid.items():mesh.add_edges_from([(u,m),(v,m)])
for a,b,c in combinations(range(12),3):
    if all(e in mid for e in [(a,b),(b,c),(a,c)]):
        nx.add_cycle(mesh,[mid[a,b],mid[b,c],mid[a,c]])
ok,emb=nx.check_planarity(mesh)
assert ok and len(mesh.edges)==120 and all(mesh.has_edge(*e) for e in E)
ring={v:[u for u in emb.neighbors_cw_order(v) if G.has_edge(v,u)] for v in G}

def cycles(H,limit):
    found=[]
    def visit(s,path,used):
        v=path[-1]
        if len(path)>=3 and H.has_edge(v,s) and path[1]<v:found.append(tuple(path))
        if len(path)==limit:return
        for u in H[v]:
            if u>s and u not in used:visit(s,path+[u],used|{u})
    for s in H:visit(s,[s],{s})
    return sorted(found,key=lambda C:(len(C),C))

short=cycles(G,9)
C=[x for x in short if len(x)==9]
assert C and not any(len(x) in (3,5,7) for x in short)
hw=Counter(sum(w[v] for v in I) for I in nx.find_cliques(nx.complement(G)))
assert (sum(w),max(hw))==(66,29)
print("seed W,A,maximal IS,#maximal IS attaining A:",sum(w),max(hw),sum(hw.values()),hw[max(hw)])
print("simple cycle counts:",dict(sorted(Counter(map(len,short)).items())))
U=(1<<len(C))-1
cm=lambda pred:sum(1<<i for i,c in enumerate(C) if pred(c))
Vmask=[cm(lambda c:v in c) for v in G]
zero=0
for v in G:
    if w[v]==0:zero|=Vmask[v]
rem=U&~zero
print("9-cycles removed by free edge operations:",zero.bit_count(),"remaining:",rem.bit_count())
print("vertex-disjoint surviving 9-cycle packing (greedy):")
packing=[];seen=set()
for c in sorted((c for i,c in enumerate(C) if rem>>i&1),key=lambda c:sum((Vmask[v]&rem).bit_count() for v in c)):
    if not seen.intersection(c):packing.append(c);seen.update(c)
print(packing)

def operations(relaxed):
    out=[]
    for u,v in E:
        b=cm(lambda c:any({c[i-1],c[i]}=={u,v} for i in range(9)))&rem
        if b:out.append((("e",u,v),min(w[u],w[v]),b,0))
    for v in G:
        ns=ring[v];d=len(ns)
        for size in range(2,d-1):  # singleton blocks are dominated by subdividing their edge
            for block in combinations(ns,size):
                S=set(block)
                if ns[0] not in S:continue  # complementary blocks define the same split
                if not relaxed and sum((ns[i-1] in S)!=(ns[i] in S) for i in range(d))!=2:continue
                def crosses(c):
                    if v not in c:return False
                    j=c.index(v)
                    return (c[j-1] in S)!=(c[(j+1)%9] in S)
                b=cm(crosses)&rem
                if b:out.append((("s",v,tuple(sorted(S))),w[v],b,1<<v))
    assert all(c>0 for _,c,_,_ in out)
    return out

def solve(ops):
    by=[[j for j,(_,_,b,_) in enumerate(ops) if b>>i&1] for i in range(len(C))]
    @lru_cache(None)
    def search(r,budget,used):
        if not r:return ()
        if not budget:return None
        cand=None;x=r
        while x:
            t=x&-x;x-=t
            a=[j for j in by[t.bit_length()-1] if ops[j][1]<=budget and not used&ops[j][3]]
            if not a:return None
            if cand is None or len(a)<len(cand):cand=a
        for j in sorted(cand,key=lambda j:-(r&ops[j][2]).bit_count()/ops[j][1]):
            _,c,b,tag=ops[j]
            s=search(r&~b,budget-c,used|tag)
            if s is not None:return (j,)+s
        return None
    for budget in range(sum(w)+1):
        ids=search(rem,budget,0)
        if ids is not None:
            return budget,[ops[j][0] for j in ids]
        search.cache_clear()
    raise AssertionError

vertexops=[(("v",v),w[v],b&rem,0) for v,b in enumerate(Vmask) if b&rem]
print("minimum weighted vertex hit (lower bound on any cover):",solve(vertexops),flush=True)
for relaxed in (False,True):
    ops=operations(relaxed)
    best=(rem.bit_count(),())
    for k in (1,2):
        for js in combinations(range(len(ops)),k):
            if sum(ops[j][1] for j in js)>2:continue
            if k==2 and ops[js[0]][3]&ops[js[1]][3]:continue
            r=rem
            for j in js:r&=~ops[j][2]
            if r.bit_count()<best[0]:best=(r.bit_count(),tuple(ops[j][0] for j in js))
    sol=solve(ops)
    print("relaxed" if relaxed else "mesh embedding","positive ops",len(ops),"minimum #9 left at budget 2",best,"minimum cover cost and positive operations",sol,flush=True)
    if not relaxed:fixed=sol
free=[("e",u,v) for u,v in E if min(w[u],w[v])==0]
def lift(ops):
    H=G.copy();weights=list(w)
    ports={(u,v):u for u,v in E for u,v in [(u,v),(v,u)]}
    for op in ops:
        if op[0]!="s":continue
        _,v,B=op
        m=len(weights);R=m+1;weights.extend([w[v]]*2)
        H.add_edges_from([(v,m),(m,R)])
        for u in B:
            x=ports[u,v]
            H.remove_edge(v,x);H.add_edge(R,x);ports[v,u]=R
    for op in ops:
        if op[0]!="e":continue
        _,u,v=op;x,y=ports[u,v],ports[v,u];p=len(weights);q=p+1
        H.remove_edge(x,y);H.add_edges_from([(x,p),(p,q),(q,y)])
        weights.extend([min(w[u],w[v])]*2)
    return H,weights

def mwis(H,weights):
    adj=[sum(1<<u for u in H[v]) for v in range(len(H))]
    @lru_cache(None)
    def dp(S):
        if not S:return 0
        v=max((i for i in range(len(H)) if S>>i&1),key=lambda i:(S&adj[i]).bit_count())
        R=S^(1<<v)
        return max(dp(R),weights[v]+dp(R&~adj[v]))
    return dp(sum(1<<v for v in H if weights[v]))
H,z=lift(free+fixed[1])
cy=cycles(H,11);counts=Counter(len(c) for c in cy)
A=mwis(H,z)
assert nx.check_planarity(H)[0] and not any(counts[i] for i in (3,5,7,9))
assert (sum(z),A)==(66+2*fixed[0],29+fixed[0])
print("free operations:",free)
print("minimum-cost fixed-embedding lift: n,m,W,A,4W-9A,cycle counts through 11:",len(H),len(H.edges),sum(z),A,4*sum(z)-9*A,dict(sorted(counts.items())),flush=True)
```
