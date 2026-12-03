```python
from itertools import combinations, product
from collections import Counter
from importlib.util import find_spec
from shutil import which
from time import monotonic
import numpy as np
import networkx as nx
from pysat.solvers import Solver

print("Local generation tools:", {x: which(x) for x in
      ("geng", "nauty-geng", "genreg", "cubicgen", "sage", "g++", "clang++")},
      {x: bool(find_spec(x)) for x in ("pynauty", "igraph", "rustworkx")}, flush=True)
start = monotonic()
n, N = 18, 26
pair = lambda a,b: (min(a,b),max(a,b))
names = ("13","14","15","23","24","25","35","45")
qe = [(18+i,18+j) for i,j in combinations(range(8),2) if set(names[i]).isdisjoint(names[j])]
qmates = (20,23,24,25)
Q = nx.Graph(qe)
qd = dict(nx.all_pairs_shortest_path_length(Q))
R = (1,1,2,3)
states = [w for w in product(range(4),repeat=8)
          if all(w[i]!=w[j] or qd[18+i][18+j]>R[w[i]] for i,j in combinations(range(8),2))]
swap = lambda w: tuple(1-c if c<2 else c for c in w)
reps = [w for w in states if w<swap(w)]
assert len(states)==108 and len(reps)==54

# Each of the 19 diamond seeds has up to three simple cubic completions.
# Once completed, allow EVERY connected disjoint-edge cut of that base, not
# just cuts that preserve the old cap or the diamond.
C = {(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)}
for cyc in ((0,3,9,2,1,8),(4,7,12),(5,6,13)):
    C.update(pair(cyc[i-1],v) for i,v in enumerate(cyc))
order = [3,8,1,9]+[i for i in range(14) if i not in (3,8,1,9)]
C = {pair(order.index(i), order.index(j)) for i,j in C}
bases = []
labelled = 0
for i,j in sorted(C):
    cap = (C-{(i,j)})|{(i,14),(j,17),(14,15),(14,16),(15,16),(15,17),(16,17)}
    for t in (1,2,3):
        other = tuple(v for v in (1,2,3) if v!=t)
        add = {(0,t),other}
        if cap & add:
            continue
        labelled += 1
        g = nx.Graph(sorted(cap|add))
        if not any(nx.is_isomorphic(g,h) for h in bases):
            bases.append(g)
print("simple completions, isomorphism classes:",labelled,len(bases),flush=True)

vp = list(combinations(range(N),2))
P = len(vp)
ii,jj = np.array(vp).T
cv = lambda v,c: 1+4*v+c
oh = [[cv(v,c) for c in range(4)] for v in range(N)]
oh += [[-cv(v,a),-cv(v,b)] for v in range(N) for a,b in combinations(range(4),2)]
pins = [[cv(18+i,c) for i,c in enumerate(w)] for w in reps]

def certificate(G):
    d = dict(nx.all_pairs_shortest_path_length(G))
    h = []
    for r in (2,3):
        f = nx.empty_graph(N)
        f.add_edges_from((i,j) for i,j in vp if d[i][j]>r)
        h.append(f)
    cycles, masks = [], []
    nb = cases = 0
    from itertools import chain
    for B in chain([()], nx.enumerate_all_cliques(h[1])):
        nb += 1
        left = set(G)-set(B)
        for A in nx.find_cliques(h[0].subgraph(left)) if left else [()]:
            cases += 1
            deleted = sum(1<<v for v in chain(A,B))
            if any(not (m&deleted) for m in masks):
                continue
            c = next(c for c in nx.cycle_basis(G.subgraph(left-set(A))) if len(c)%2)
            assert all(G.has_edge(c[i-1],v) for i,v in enumerate(c))
            cycles.append(c)
            masks.append(sum(1<<v for v in c))
    print("eligible B, maximal-A cases, cycles (first disjoint for each case):",
          nb,cases,cycles,flush=True)

hist = Counter()
best = 109
totals = Counter()

def cover(base):
    global best
    edges = sorted(pair(i,j) for i,j in base.edges())
    records = []
    for e,f in combinations(edges,2):
        vs = sorted(set(e+f))
        if len(vs)!=4:
            continue
        H = base.copy()
        H.remove_edges_from((e,f))
        if not nx.is_connected(H):
            continue
        # The Q automorphism group induces S2 wr S2 on its four mates.
        # The three choices are the three pair partitions of the four ends.
        for t in vs[1:]:
            ports = (vs[0],t,*[v for v in vs[1:] if v!=t])
            records.append((e,f,ports))
    m = len(records)
    totals["cut_wire_choices"] += m
    adj = np.zeros((m,N,N),dtype=np.uint8)
    for i,j in edges+qe:
        adj[:,i,j]=adj[:,j,i]=1
    for z,(e,f,ports) in enumerate(records):
        for i,j in (e,f):
            adj[z,i,j]=adj[z,j,i]=0
        for i,j in zip(ports,qmates):
            adj[z,i,j]=adj[z,j,i]=1
    assert np.all(adj.sum(axis=2)==3)
    # A finite-domain SAT encoding: exactly one cut/wiring selector is true.
    # For every radius/pair, the following truth table is its exact Tseitin
    # definition under those selectors. Resolving a witness clause against the
    # tables gives negative units on exactly the selectors where it is false.
    walk2 = adj@adj
    d1 = adj[:,ii,jj].astype(bool)
    d2 = d1 | (walk2[:,ii,jj]!=0)
    d3 = d2 | ((walk2@adj)[:,ii,jj]!=0)
    close = np.stack((d1,d2,d3),axis=1)
    packed = np.packbits(close.transpose(1,2,0),axis=2,bitorder="little")
    predicates = [int.from_bytes(row.tobytes(),"little") for rad in packed for row in rad]
    rem = (1<<m)-1
    while rem:
        z = (rem & -rem).bit_length()-1
        e,f,ports = records[z]
        G = base.copy()
        G.remove_edges_from((e,f))
        G.add_edges_from(qe)
        G.add_edges_from(zip(ports,qmates))
        d = dict(nx.all_pairs_shortest_path_length(G,cutoff=3))
        assert all(close[z,r-1,k]==(d[i].get(j,4)<=r)
                   for k,(i,j) in enumerate(vp) for r in (1,2,3))
        conflicts = [[-cv(i,c),-cv(j,c)] for k,(i,j) in enumerate(vp)
                     for c,r in enumerate(R) if close[z,r-1,k]]
        survive = []
        with Solver(name="m22",bootstrap_with=oh+conflicts) as col:
            for w,pin in zip(reps,pins):
                if not col.solve(assumptions=pin):
                    continue
                model = set(col.get_model())
                a = tuple(next(c for c in range(4) if cv(i,c) in model) for i in range(N))
                assert a[18:]==w and all(a[i]!=a[j] or d[i].get(j,4)>R[a[i]] for i,j in vp)
                if not survive:
                    witness=a
                survive.extend((w,swap(w)))
                bad = 0
                for k,(i,j) in enumerate(vp):
                    if a[i]==a[j]:
                        bad |= predicates[(R[a[i]]-1)*P+k]
                assert bad & (1<<z)==0
                rem &= bad
                totals["witness_clauses"]+=1
        score=len(survive)
        hist[score]+=1
        totals["fully_scored"]+=1
        if score<best:
            best=score
            print("new scored minimum",best,"cap",sorted(set(edges)-{e,f}),
                  "seams",list(zip(ports,qmates)),
                  "witness","".join(map(str,witness)) if score else None,
                  "core mask",hex(sum(1<<states.index(w) for w in survive)),flush=True)
        if not score:
            certificate(G)
            return False
    totals["exhausted_bases"]+=1
    return True

for base in bases:
    if not cover(base):
        break
print("exact totals",dict(totals),"scored histogram",sorted(hist.items()),
      "seconds",round(monotonic()-start,2),flush=True)
```
