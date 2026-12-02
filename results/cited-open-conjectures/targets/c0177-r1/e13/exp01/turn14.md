```python
from itertools import combinations
from collections import Counter
import networkx as nx

# Rebuild the switch that raises min |D| from zero to two. Give it a
# short cycle-and-matching encoding, and check its lower bound without SAT.
P = [p for p in combinations(range(5), 2) if p not in [(0,1),(2,3)]]
seed = nx.Graph()
seed.add_nodes_from(range(44))
ports = []
for i in range(5):
    ix = {p:8*i+j for j,p in enumerate(P)}
    seed.add_edges_from((ix[p],ix[q]) for p,q in combinations(P,2) if set(p).isdisjoint(q))
    ports.append(([ix[(2,4)],ix[(3,4)]],[ix[(0,4)],ix[(1,4)]]))
for i in range(5):
    a,b = ports[i][1]
    c,d = ports[(i+1)%5][0]
    seed.add_edge(a,c)
    if i<4:
        seed.add_edges_from([(b,40+i),(40+i,d)])
    else:
        seed.add_edge(b,d)
seed.add_edges_from([(40,41),(42,43)])
old = [(9,13),(15,40)]
new = [(9,15),(13,40)]
h = seed.copy()
h.remove_edges_from(old)
h.add_edges_from(new)
assert all(d==3 for _,d in h.degree()) and nx.is_connected(h)
assert nx.to_graph6_bytes(h,header=False).strip()==b'kBjAS_?????B?I?GCAO@g???????????K??I??B??OH??@G????????????????B????g???B???CAO???C_???????????C?????????B?????I?O???K????CAO????@G@?O?????@?C??G???_A??????G?c'

def match(g,free,M):
    if not free:
        yield M
        return
    u=min(free)
    for v in sorted(free.intersection(g[u])):
        yield from match(g,free-{u,v},M+[(u,v)])

def normalize(cy):
    i=cy.index(min(cy));s=cy[i:]+cy[:i]
    return min(tuple(s),tuple(s[:1]+s[:0:-1]))

choices=[]
for M in match(h,set(h)-{u for e in new for u in e},new):
    f=h.copy()
    f.remove_edges_from(M)
    assert all(d==2 for _,d in f.degree())
    cycles=sorted(map(normalize,nx.cycle_basis(f)),key=lambda c:(len(c),c))
    if sum(len(c)%2 for c in cycles)!=4:
        continue
    choices.append(((len(cycles),max(map(len,cycles)),cycles),M))
assert choices
(_,_,cycles),M=min(choices)
order=[u for cyc in cycles for u in cyc]
label={u:i for i,u in enumerate(order)}
G=nx.relabel_nodes(h,label,copy=True)
S=nx.relabel_nodes(seed,label,copy=True)
matching=sorted(tuple(sorted((label[u],label[v]))) for u,v in M)
lengths=list(map(len,cycles))
# Each entry pairs the least currently unmatched vertex with that entry.
partners=[b for a,b in matching]
g=nx.Graph()
g.add_nodes_from(range(44))
offset=0
for L in lengths:
    g.add_edges_from((offset+j,offset+(j+1)%L) for j in range(L))
    offset+=L
unmatched=set(g)
for b in partners:
    a=min(unmatched)
    assert a!=b and b in unmatched and not g.has_edge(a,b)
    g.add_edge(a,b);unmatched-= {a,b}
assert not unmatched and nx.utils.graphs_equal(g,G)
before=sorted(tuple(sorted((label[u],label[v]))) for u,v in old)
after=sorted(tuple(sorted((label[u],label[v]))) for u,v in new)
assert set(after)<=set(matching)
print("Reconstruction: consecutive cycle lengths",lengths,"matching partner list",partners)
print("Parent -> target: remove",before,"insert",after)

def verify(g,w):
    d=dict(nx.all_pairs_shortest_path_length(g))
    cd=[{i for i in g if w[i]==ch} for ch in "ABCD"]
    mins=[min((d[u][v] for u,v in combinations(a,2)),default=None) for a in cd]
    assert len(w)==len(g) and set(w)<=set("ABCD")
    assert all(m is None or m>r for m,r in zip(mins,(1,1,2,3)))
    assert nx.is_bipartite(g.subgraph(cd[0]|cd[1]))
    return mins,sorted(cd[2]),sorted(cd[3])

word='AAABBBCCDCBAACBBCDABBAAAAAABBBCCAAABBBCCABBA'
targetword=''.join(word[u] for u in order)
print("Target witness",targetword,"min distances and C,D",verify(g,targetword))

def audit(g):
    n=len(g);V=(1<<n)-1
    nb=[sum(1<<v for v in g[u]) for u in range(n)]
    def bits(x):
        while x:
            b=x&-x;yield b.bit_length()-1;x^=b
    # nx.find_cliques lists all maximal C in the compatibility graph.
    d=dict(nx.all_pairs_shortest_path_length(g))
    comp=nx.Graph();comp.add_nodes_from(range(n))
    comp.add_edges_from((u,v) for u,v in combinations(range(n),2) if d[u][v]>2)
    def oddcycle(alive):
        p=[-1]*n;dep=[-1]*n
        for root in bits(alive):
            if dep[root]>=0:continue
            dep[root]=0;p[root]=root;q=[root]
            for u in q:
                for v in bits(nb[u]&alive):
                    if dep[v]<0:
                        dep[v]=1+dep[u];p[v]=u;q.append(v)
                    elif dep[u]%2==dep[v]%2:
                        a,b=u,v;path=0
                        while a!=b:
                            if dep[a]<dep[b]:a,b=b,a
                            path|=1<<a;a=p[a]
                        cycle=path|(1<<a)
                        assert cycle.bit_count()%2==1
                        return cycle
        return 0
    stat=Counter();w0=None
    for C in nx.find_cliques(comp):
        stat["maximal_C"]+=1
        rem=V^sum(1<<u for u in C)
        cycle=oddcycle(rem)
        if not cycle:
            stat["bipartite_without_D"]+=1
            if w0 is None:
                side=nx.algorithms.bipartite.color(g.subgraph(list(bits(rem))))
                w0=''.join("C" if u in C else "AB"[side[u]] for u in range(n))
                verify(g,w0)
            continue
        # A singleton D must lie on this cycle. Test each such vertex.
        for v in bits(cycle):
            stat["single_deletions_tested"]+=1
            if not oddcycle(rem^(1<<v)):
                stat["successful_single_deletions"]+=1
    return dict(stat),w0

for name,x in [("target",g),("parent",S)]:
    stat,w=audit(x)
    print(name,stat,"D-free witness",w,flush=True)
    if name=="target":
        assert not stat.get("bipartite_without_D",0) and not stat.get("successful_single_deletions",0)
    else:
        assert w is not None
# Global lower bound: any feasible C extends to some maximal C in G;
# drop from D the vertices absorbed into C. This preserves bipartiteness
# and cannot increase |D|.
```
