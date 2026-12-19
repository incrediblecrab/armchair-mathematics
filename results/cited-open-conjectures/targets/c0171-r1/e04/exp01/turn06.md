```python
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

def types(g):
    return Counter(tuple(sorted((g.degree[u], g.degree[v]))) for u,v in g.edges())

def exact(C):
    return sum(c/sp.sqrt(a*b) for (a,b),c in C.items())

# If x,y are mutual unique farthest centers, every other vertex is
# within r-1 of BOTH. Thus a connected double deletion retains radius
# >= r. At r>=4 its two singleton Randic changes are exactly additive:
# no surviving edge can touch a neighbor of each deleted vertex.
#
# Handle a DISCONNECTED double deletion by opening the two sides into
# a chain. In a 2-connected graph each side contains an x-y path.
# If their terminal distances are a,b, a chain of j periods has
# terminal distance j(a+b) and Randic index jR + a fixed end correction.
# Yang-Lu, divided by j, then gives R >= (a+b)/2 >= dist_G(x,y).
def check_separator(g,x,y):
    rest = g.copy()
    rest.remove_nodes_from((x,y))
    comps = list(nx.connected_components(rest))
    assert len(comps)>=2 and not g.has_edge(x,y)
    side = [g.subgraph(comps[0] | {x,y}),
            g.subgraph(set().union(*comps[1:]) | {x,y})]
    lengths = [nx.shortest_path_length(z,x,y) for z in side]
    C = types(g)
    correction = None
    for j in (1,2,4):
        chain = nx.Graph()
        for i in range(2*j):
            start,end = (x,y) if i%2==0 else (y,x)
            def label(v):
                if v==start: return ("terminal",i)
                if v==end: return ("terminal",i+1)
                return (i,v)
            chain.add_edges_from((label(u),label(v)) for u,v in side[i%2].edges())
        assert nx.shortest_path_length(chain,("terminal",0),("terminal",2*j)) == j*sum(lengths)
        diff = types(chain)
        diff.subtract({p:j*c for p,c in C.items()})
        if correction is None:
            correction = diff
        assert diff == correction
    return lengths,sp.expand(exact(correction))

def theta(lengths):
    g=nx.Graph()
    i=2
    for k in lengths:
        nx.add_path(g,[0]+list(range(i,i+k-1))+[1])
        i+=k-1
    return g

for lengths in ((4,4,4),(7,7,7,7,7),(4,7,9)):
    g=theta(lengths)
    print("opening certificate: path lengths",lengths,
          "side distances and fixed end correction",check_separator(g,0,1),
          "R",exact(types(g)))

# The remaining connected even-path exception only needs a correction
# when the deletion is P_(2r), hence n=2r+2. A spanning tree extending
# a maximum-degree star gives Delta <= n-2r+2 = 4. In a 2-connected
# graph delta>=2, so the singleton lower bound below already pays the
# entire parent deficit. It applies to each endpoint of an r>=4 pair.
eps=sp.Rational(3,2)-sp.sqrt(2)
for d in (2,3,4):
    floor=sp.Rational(d,2)*(1/sp.sqrt(d)-1/(2*sp.sqrt(2)))
    assert sp.simplify(floor-eps).is_positive
    print("exceptional-path singleton gain lower bound at degree",d,":",floor)

# Test the resulting counting obstruction. If more than half the
# vertices pass exact singleton deletion, their distinct source centers
# cannot all be outside that set. A source chosen from the set belongs
# to a MUTUAL pair of eligible centers: its own source is at distance r
# and hence must equal its unique farthest vertex.
#
# Can one assume that more than half are eligible in every 2-connected
# graph? Test a deliberately unbalanced example exactly, without
# expanding its millions of edges. Take K_(k,h), partition its h-side
# into groups of size s, join each group to a private vertex, and give
# each PAIR of private vertices one shared new neighbor of degree two.
def grouped(k,s,b):
    assert b>=4 and b%2==0 and s>=2 and k>=2
    h=s*b
    size={"H0":1,"H*":k-1, "A0":1,"A0*":s-1,"A1":s,"A*":h-2*s,
          "P0":1,"P1":1,"P*":b-2, "W0":1,"W*":b//2-1}
    edges={}
    for H in ("H0","H*"):
        for A in ("A0","A0*","A1","A*"):
            edges[H,A]=size[H]*size[A]
    for A,P in (("A0","P0"),("A0*","P0"),("A1","P1"),("A*","P*")):
        edges[A,P]=size[A]
    for P,W in (("P0","W0"),("P1","W0"),("P*","W*")):
        edges[P,W]=size[P]
    return size,edges

def quotient_types(size,edges,delete=None):
    if delete is not None:
        assert size[delete]==1
    deg=Counter()
    for (a,b),c in edges.items():
        if delete not in (a,b):
            assert c%size[a]==c%size[b]==0
            deg[a]+=c//size[a]
            deg[b]+=c//size[b]
    C=Counter()
    for (a,b),c in edges.items():
        if delete not in (a,b):
            C[tuple(sorted((deg[a],deg[b])))]+=c
    return C

def compare(C,integer=0):
    B=1<<100
    z=integer*B+sum(c*isqrt(B*B//(a*b)) for (a,b),c in C.items())
    lo=z+sum(min(c,0) for c in C.values())
    hi=z+sum(max(c,0) for c in C.values())
    if lo>0 or hi<0:
        return 1 if lo>0 else -1
    return int(sp.sign(sp.simplify(exact(C)+integer)))

for k,s,b in ((63,3,4),(63,3,120000)):
    size,edges=grouped(k,s,b)
    C=quotient_types(size,edges)
    Q=nx.Graph()
    Q.add_edges_from(edges)
    n=sum(size.values())
    # Each nonempty block adjacency is biregular, so BFS from a
    # singleton reaches its entire distance layer in the quotient.
    answers={}
    eligible=0
    for v,mult in (("H0",k),("A0",s*b),("P0",b),("W0",b//2)):
        d=nx.single_source_shortest_path_length(Q,v)
        e=max(d.values())
        far=sum(size[u] for u,t in d.items() if t==e)
        diff=C.copy()
        diff.subtract(quotient_types(size,edges,v))
        sg=compare(diff)
        answers[v]=(mult,e,far,sg)
        eligible+=mult*(sg>=0)
        if b==120000 and v=="A0":
            print("Exact R(G)-R(G-v) for a majority-class vertex:",sp.expand(exact(diff)))
    r=min(z[1] for z in answers.values())
    assert compare(C,-r)>0
    print("k,s,number of groups",(k,s,b),"n",n,"degree types",sorted(C.items()),
          "classes (size,ecc,#farthest,sign of deletion gain)",answers,
          "eligible",eligible,"R-r",sp.expand(exact(C)-r))
    if b==120000:
        assert 2*eligible<n
        assert all(z[2]>1 for z in answers.values() if z[1]==r)
        print("The majority-eligible shortcut fails, but the actual witness test rejects:",
              eligible,"eligible vertices and zero unique-farthest targets.")
```
