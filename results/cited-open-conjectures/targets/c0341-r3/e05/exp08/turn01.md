```python
import networkx as nx
from functools import lru_cache
from collections import Counter, defaultdict

core = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
G = nx.Graph()
G.add_nodes_from(range(12))
paths = []
w = [int(v not in (0,3)) for v in range(12)]
for i, ((u,v), l) in enumerate(zip(core,L)):
    p = [u] + list(range(len(w),len(w)+l-1)) + [v]
    w.extend([int(i in H)]*(l-1))
    nx.add_path(G,p)
    paths.append(p)
for i in (5,17,25):
    a,y,b = paths[i][1:4]
    z = len(w)
    w.extend([w[y]]*5)
    G.add_edges_from([(a,z),(b,z)])
    nx.add_path(G,[y,z+1,z+2,z+3,z+4,z])

edges = sorted(tuple(sorted(e)) for e in G.edges())
index = {e:i for i,e in enumerate(edges)}
cycles = []
def walk(p):
    for v in G[p[-1]]:
        if v == p[0]:
            if len(p) in (3,5,7) and p[1]<p[-1]:
                cycles.append(tuple(index[tuple(sorted(e))] for e in zip(p,p[1:]+p[:1])))
        elif len(p)<7 and v>p[0] and v not in p:
            walk(p+[v])
for v in G: walk([v])
print("seed n,m,planar,short odd cycles:",len(G),len(edges),nx.check_planarity(G)[0],dict(Counter(map(len,cycles))),flush=True)
assert all(len(C)==7 for C in cycles)

def mwis(G, weights):
    adj = [sum(1<<u for u in G[v]) for v in range(len(G))]
    @lru_cache(None)
    def f(m):
        if not m: return 0
        v = max((i for i in range(len(G)) if m>>i&1),key=lambda i:(adj[i]&m).bit_count())
        rest=m^(1<<v)
        return max(f(rest), weights[v]+f(rest&~adj[v]))
    return f(sum(1<<v for v,x in enumerate(weights) if x))
A=mwis(G,w)
print("seed reference W,A,3W-7A:",sum(w),A,3*sum(w)-7*A,flush=True)

# A minimal transversal uses at most one edge of any identical incidence class.
classes=defaultdict(list)
for e in range(len(edges)):
    s=sum(1<<j for j,c in enumerate(cycles) if e in c)
    if s: classes[s].append(e)
# Keep classes that participate in the same cycles near each other in the diagram.
order=[]
todo=set(classes)
touched=0
while todo:
    s=min(todo,key=lambda s:(-(s&touched).bit_count(),(s&~touched).bit_count(),min(classes[s])))
    order.append(s); todo.remove(s); touched|=s
N=len(order)
print("active edges, incidence classes:",sum(map(len,classes.values())),N,flush=True)

# ZDD terminals: 0 = empty family; 1 = family containing the empty set.
nodes=[(N,0,0),(N,0,0)]
@lru_cache(None)
def node(i,l,h):
    if not h: return l
    nodes.append((i,l,h))
    return len(nodes)-1
def split(x,i):
    a,l,h=nodes[x]
    return (l,h) if a==i else (x,0)
@lru_cache(None)
def nonsup(x,y):  # sets in x containing no member of y
    if not x or y==1 or x==y: return 0
    if not y: return x
    i=min(nodes[x][0],nodes[y][0])
    xl,xh=split(x,i); yl,yh=split(y,i)
    return node(i,nonsup(xl,yl),nonsup(nonsup(xh,yl),yh))
suffix=[0]*(N+1)
for i in reversed(range(N)): suffix[i]=suffix[i+1]|order[i]
@lru_cache(None)
def minimal(i,U):
    if not U: return 1
    if U&~suffix[i]: return 0
    lo=minimal(i+1,U)
    if not (U&order[i]): return lo
    hi=minimal(i+1,U&~order[i])
    return node(i,lo,nonsup(hi,lo))
root=minimal(0,(1<<len(cycles))-1)
@lru_cache(None)
def hist(x,expanded):
    if x<2: return Counter({0:1}) if x else Counter()
    i,l,h=nodes[x]
    c=hist(l,expanded).copy()
    mult=len(classes[order[i]]) if expanded else 1
    for k,n in hist(h,expanded).items(): c[k+1]+=mult*n
    return c
print("minimal F by size, class patterns:",sorted(hist(root,False).items()))
print("minimal F by size, actual edge sets:",sorted(hist(root,True).items()))
@lru_cache(None)
def cheapest(x):
    if x==0: return (10**6,())
    if x==1: return (0,())
    i,l,h=nodes[x]
    e=min(classes[order[i]],key=lambda e:(min(w[v] for v in edges[e]),e))
    c,F=cheapest(h)
    return min(cheapest(l),(c+min(w[v] for v in edges[e]),(e,)+F))
c,F=cheapest(root)
print("min reference cost, F (vertex pairs), repaired score:",c,[edges[e] for e in F],3*sum(w)-7*A-c)
print("ZDD nodes including intermediate nodes:",len(nodes))
```

