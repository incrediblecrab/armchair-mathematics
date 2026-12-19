```python
from itertools import combinations, permutations, product
from collections import Counter
import hashlib
import networkx as nx
from pysat.solvers import Solver

def graph(cycles,paths):
    g=nx.Graph()
    for c in cycles: nx.add_cycle(g,c)
    for p in paths: nx.add_path(g,p)
    return g

def instance(g,p):
    n=len(g); adj=[list(g[v]) for v in range(n)]
    assert nx.is_connected(g) and set(g)==set(range(n))
    assert len(set(p))==len(p) and all(len(adj[v])==3-(v in p) for v in g)
    for i,v in enumerate(p): adj[v].append(n+i)
    L=lambda v,a:4*v+a+1
    f=[]
    for v in range(n+len(p)):
        row=[L(v,a) for a in range(4)]
        f.append(row); f.extend([-a,-b] for a,b in combinations(row,2))
    for v,(i,j,k) in enumerate(adj):
        for u in (i,j,k):
            if v<u: f.extend([-L(u,a),-L(v,a)] for a in range(4))
        for a,b,c in list(permutations(range(4),3))+[(a,)*3 for a in range(4)]:
            f.append([-L(i,a),-L(j,b),-L(k,c)])
    return f,L,adj

def canon(w):
    d={}; return tuple(d.setdefault(x,len(d)) for x in w)
def words(n):
    def extend(w,m):
        if len(w)==2*n: yield w; return
        for a in range(min(3,m+1)+1):
            if len(w)%2 and a==w[-1]: continue
            yield from extend(w+(a,),max(a,m))
    return list(extend((),-1))

B=graph([(0,1,6),(0,1,8,2,9,4),(3,5,7,10)],[(2,3),(4,11,5),(6,7)])
C=graph([(0,6,1,7),(3,8,5,9)],[(0,4,2,1),(2,3),(4,5)])
r=nx.Graph()
sites={}
for i,(g,p) in enumerate([(B,(10,8,9,11))]+[(C,(9,8,7,6))]*3,1):
    off=len(r)
    r.update(nx.relabel_nodes(g,{u:u+off for u in g}))
    sites[i]=dict(zip((j for j in range(5) if j!=i),(off+u for u in p)))
for i,j in combinations(range(1,5),2): r.add_edge(sites[i][j],sites[j][i])
rp=tuple(sites[i][0] for i in range(1,5))
def checked(g,p,triples):
    f,L,adj=instance(g,p)
    n=len(g); tables={}; witnesses=bytearray()
    with Solver(name='g4',bootstrap_with=f) as s:
        for tri in triples:
            states=set(); vs=tuple(v for i in tri for v in (n+i,p[i]))
            for w in words(len(tri)):
                if not s.solve(assumptions=[L(v,a) for v,a in zip(vs,w)]): continue
                m=set(s.get_model())
                c=[next(a for a in range(4) if L(v,a) in m) for v in range(n+len(p))]
                assert tuple(c[v] for v in vs)==w
                assert all(len({c[u] for u in ns})==2 and all(c[u]!=c[v] for u in ns) for v,ns in enumerate(adj))
                states.add(w); witnesses.extend(c)
            tables[tri]=states
    return tables,witnesses
rt,rw=checked(r,rp,[tuple(range(4))])
print("residual ports",rp,"verified assignments",len(rw)//46,"sha256(witness bytes)",hashlib.sha256(rw).hexdigest(),flush=True)
K=nx.Graph([(0,1)])
for t,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4): nx.add_path(K,[a,t,b])
kt,kw=checked(K,tuple(range(4,9)),combinations(range(5),3))
print("K projected witnesses checked",sum(map(len,kt.values())),flush=True)
# Fix *any* admissible interior colouring of a cap. Each port permits
# precisely two exterior colours, independently. Which of the 12^3 boxes
# can that colouring use to mate its selected ordered triple to K?
options=[(a,b) for a in range(4) for b in combinations([j for j in range(4) if j!=a],2)]
def packed(box):
    return min(tuple((z[a],tuple(sorted(z[v] for v in b))) for a,b in box) for z in permutations(range(4)))
for tri,T in kt.items():
    hist=Counter(); bad=set()
    for box in product(options,repeat=3):
        m=sum(canon(y for (a,b),c in zip(box,ext) for y in (a,c)) in T for ext in product(*(b for a,b in box)))
        hist[m]+=1
        if not m: bad.add(packed(box))
    print("triple",tri,"box intersection histogram",sorted(hist.items()),"bad orbits",len(bad),sorted(bad)[:8],flush=True)

A=graph([(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)])
ap=(11,8,10,9); pairs=list(combinations(range(6),2))
cuts=sorted(tuple(sorted(e)) for e in A.edges if not set(e)&set(ap) and frozenset(e) not in set(map(frozenset,nx.bridges(A))))
counts=Counter()
for e in cuts:
    ports=ap+e
    adj0=frozenset((i,j) for i,j in pairs if A.has_edge(ports[i],ports[j]) and set((ports[i],ports[j]))!=set(e))
    D=Counter({adj0:1})
    for length in range(1,5):
        new=Counter()
        for adj,freq in D.items():
            for i,j in pairs:
                nxt=frozenset([(i,j)]+[(s,t) for s,t in adj if s not in (i,j) and t not in (i,j)])
                new[nxt]+=freq
        D=new
        if length in (3,4):
            for adj,freq in D.items():
                counts[length,'all six']+=freq*(15-len(adj))
                counts[length,'original four']+=freq*sum(t<4 and (s,t) not in adj for s,t in pairs)
print("simple ordered rung words with a closing pair",sorted(counts.items()))
print("with all 24 port orders",sorted((key,24*v) for key,v in counts.items()))
```
