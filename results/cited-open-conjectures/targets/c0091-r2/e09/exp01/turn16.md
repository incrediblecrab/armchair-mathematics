```python
import itertools
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def norm(t):
    d = {v:i for i,v in enumerate(dict.fromkeys(t))}
    return tuple(d[v] for v in t)

states = sorted({norm(t) for t in itertools.product(range(6), repeat=6)
                 if all(t[i] != t[i+1] for i in (0,2,4))})
assert len(states) == 87
idx = {s:i for i,s in enumerate(states)}
def mask(ss): return sum(1 << idx[s] for s in ss)
def rev(t): return norm(tuple(t[i^1] for i in range(6)))
bare = {t for t in states if len(set(t[::2])) == 1 and len(set(t[1::2])) == 2}
assert mask(bare) == 0x182

gp = nx.Graph()
for i in range(7):
    gp.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])

def cut(g,v):
    p = tuple(sorted(g[v]))
    G = g.copy()
    G.remove_node(v)
    return G,p

def open_graph(shore):
    g,p = shore
    h = g.copy()
    e = tuple(range(max(h)+1, max(h)+4))
    h.add_edges_from(zip(p,e))
    return h, set(g), tuple(i for t in zip(p,e) for i in t)

# The bounded solver forbids exactly the monochromatic and rainbow
# neighbour triples, with no equality auxiliaries or shore relations.
def palette(g, constrained, k, boundary=(), queries=None):
    nodes = sorted(g)
    x = {(v,c):1+k*i+c for i,v in enumerate(nodes) for c in range(k)}
    cnf = []
    for v in nodes:
        cnf.append([x[v,i] for i in range(k)])
        cnf.extend([-x[v,i],-x[v,j]] for i,j in itertools.combinations(range(k),2))
    for u,v in g.edges:
        cnf.extend([-x[u,i],-x[v,i]] for i in range(k))
    rainbow = list(itertools.permutations(range(k),3))
    for v in constrained:
        a,b,d = sorted(g[v])
        cnf.extend([-x[a,c],-x[b,c],-x[d,c]] for c in range(k))
        cnf.extend([-x[a,i],-x[b,j],-x[d,h]] for i,j,h in rainbow)
    with Solver(name="g4", bootstrap_with=cnf) as s:
        if queries is not None:
            return {t for t in queries if max(t)<k and
                    s.solve(assumptions=[x[v,c] for v,c in zip(boundary,t)])}
        if not s.solve():return None
        pos = set(y for y in s.get_model() if y>0)
        w = {v:next(c for c in range(k) if x[v,c] in pos) for v in nodes}
        assert all(w[u]!=w[v] for u,v in g.edges)
        assert all(len({w[u] for u in g[v]})==2 for v in constrained)
        return w

# Unrestricted colours are equivalence classes on all actual and exterior
# vertices. The neighbourhood clauses demand at least one equal pair but
# forbid all three equal. Transitivity makes this exact without a palette.
def unrestricted(g,constrained,boundary=(),queries=None):
    vs = sorted(g)
    x = {p:i+1 for i,p in enumerate(itertools.combinations(vs,2))}
    def eq(a,b):return x[tuple(sorted((a,b)))]
    cs = []
    for i,j,k in itertools.combinations(vs,3):
        a,b,c = eq(i,j),eq(j,k),eq(i,k)
        cs.extend(([-a,-b,c],[-b,-c,a],[-c,-a,b]))
    cs.extend([-eq(a,b)] for a,b in g.edges)
    for v in constrained:
        a,b,c = [eq(j,k) for j,k in itertools.combinations(g[v],2)]
        cs.extend(([a,b,c],[-a,-b,-c]))
    with Solver(name="g3",bootstrap_with=cs) as s:
        if queries is None:return s.solve()
        return {t for t in queries if s.solve(assumptions=[
            eq(boundary[i],boundary[j])*(1 if t[i]==t[j] else -1)
            for i,j in itertools.combinations(range(6),2)])}

res={}
for v in (0,7):
    h,vs,bd = open_graph(cut(gp,v))
    bounded = {rev(t) for t in palette(h,vs,4,bd,states)}
    free = {rev(t) for t in unrestricted(h,vs,bd,states)}
    missing4 = {t for t in states if max(t)<4} - bounded
    missingU = set(states)-free
    print("socket",v,"in replacing-shore coordinates: four",len(bounded),
          "unrestricted",len(free),"missing masks",hex(mask(missing4)),hex(mask(missingU)))
    assert missing4==missingU==bare
    res[v]=bounded
print("unmodified GP unrestricted SAT",unrestricted(gp,set(gp)))

def numbered(g,p,start):
    tr={v:i for i,v in enumerate(sorted(g),start)}
    return nx.relabel_nodes(g,tr),tuple(tr[v] for v in p)

tri=cut(nx.complete_graph(4),0)
parent=nx.from_graph6_bytes(b"MU??OX_KGK?XP?a?_")
piece,p=cut(parent,12)
pieces=[tri,tri,(piece,(p[2],p[0],p[1]))]
g19=nx.Graph(); ports=[]
for g,p in pieces:
    h,q=numbered(g,p,len(g19))
    g19=nx.compose(g19,h);ports.append(q)
for i in range(3):g19.add_edge(ports[i][1],ports[(i+1)%3][2])
shore=(g19,tuple(q[0] for q in ports))
assert nx.is_connected(g19) and len(g19)==19
h,vs,bd=open_graph(shore)
f3=palette(h,vs,3,bd,states)
f4=palette(h,vs,4,bd,states)
fu=unrestricted(h,vs,bd,states)
assert mask(f4)==0x1c1df8efc771fff703f3 and mask(fu)==0x7c3c3ff8ffc7f1ffff03f3
print("order-19 shore",nx.to_graph6_bytes(g19,header=False).strip().decode(),"ports",shore[1],
      "relations at 3/4/unrestricted",len(f3),len(f4),len(fu),
      "extra by number of boundary colours",dict(Counter(max(t)+1 for t in fu-f4)),
      "four-state socket matches",len(f4&res[0]),len(f4&res[7]))

def expand(chosen):
    g=nx.Graph();port={};n=0
    for v in range(14):
        ns=sorted(gp[v])
        if v in chosen:
            piece,p=numbered(*chosen[v],n);g=nx.compose(g,piece);n+=len(piece)
        else:
            p=(n,)*3;g.add_node(n);n+=1
        for u,i in zip(ns,p):port[v,u]=i
    g.add_edges_from((port[v,u],port[u,v]) for u,v in gp.edges)
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree) and len(g.edges)==3*n//2
    return g

for replacements in [{0:shore},{0:shore,7:tri},{0:shore,7:tri,3:cut(nx.complete_bipartite_graph(3,3),0)}]:
    g=expand(replacements)
    w=palette(g,set(g),3)
    if w is None:w=palette(g,set(g),4)
    assert w is not None
    print("expanded sites",list(replacements),"order",len(g),"exact minimum",len(set(w.values())),
          "graph6",nx.to_graph6_bytes(g,header=False).strip().decode(),
          "verified vertex witness","".join(str(w[v]) for v in range(len(g))))
```
