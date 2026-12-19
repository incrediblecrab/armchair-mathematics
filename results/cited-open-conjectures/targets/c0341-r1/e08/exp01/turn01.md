```python
from pathlib import Path

src = r'''
import itertools as it
import time, json
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
def edge(u,v): return ei[tuple(sorted((u,v)))]
perms = sorted({tuple(edge(g[u],g[v]) for u,v in E)
                for g in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()})
assert len(perms)==120
cyc = {3:set(),4:set(),5:set()}
def extend(p):
    if len(p)>=3 and G.has_edge(p[-1],p[0]) and p[1]<p[-1]:
        cyc[len(p)].add(tuple(sorted(edge(a,b) for a,b in zip(p,p[1:]+p[:1]))))
    if len(p)<5:
        for v in G[p[-1]]:
            if v>p[0] and v not in p: extend(p+[v])
for u in G: extend([u])

# a_i means x_i=2; c_i means x_i=6. Both false means x_i=4.
a=lambda i:i+1
c=lambda i:i+31
base=[[-a(i),-c(i)] for i in range(30)]
for t in sorted(cyc[3]):
    for i in t:
        j,k=(v for v in t if v!=i)
        base += [[-c(j),-c(k),a(i)],[-c(i),-a(j),-a(k)]]
for t in sorted(cyc[4]):
    for i in t:
        base.append([-a(i)]+[-c(j) for j in t if i!=j])
for t in sorted(cyc[5]): base.append([-c(j) for j in t])

# Lex-maximize the unit-edge mask over automorphisms; stop at a prefix
# to keep the outer SAT small. Omitting the suffix only weakens the filter.
def lexclauses(depth):
    n=60; clauses=[]
    for p in perms:
        eq=None
        for i,j in enumerate(p[:depth]):
            if i==j: continue
            guard=[] if eq is None else [-eq]
            clauses.append(guard+[c(i),-c(j)])
            n+=1
            clauses.append(guard+[-c(i),-c(j),n])
            clauses.append(guard+[c(i),c(j),n])
            eq=n
    return clauses

pairs=list(it.combinations(range(5),2))
P=[sum(1<<j for j in q) for q in pairs]
def z(v,i): return 61+10*v+i
colcnf=[]
for v in range(12):
    colcnf.append([z(v,i) for i in range(10)])
    colcnf.extend([[-z(v,i),-z(v,j)] for i,j in it.combinations(range(10),2)])
colcnf.append([z(0,0)])
nr=lambda i:181+i  # require different terminal labels
nd=lambda i:211+i  # require nondisjoint terminal labels
for i,(u,v) in enumerate(E):
    for j,k in it.product(range(10),repeat=2):
        t=(P[j]&P[k]).bit_count()
        binary=[-z(u,j),-z(v,k)]
        if t==0: colcnf.append([-nd(i)]+binary)
        if t==2: colcnf.append([-nr(i)]+binary)
        if t!=0: colcnf.append([-c(i)]+binary)
col=Solver(name="g4",bootstrap_with=colcnf)
def coloring(xs):
    units=[i for i,x in enumerate(xs) if x==6]
    fixed=[c(i) if xs[i]==6 else nd(i) if xs[i]==2 else nr(i) for i in range(30)]
    strict=[nr(i) for i in range(30)]
    allinter=[nd(i) for i,x in enumerate(xs) if x!=6]
    for stage,extra in enumerate((strict+allinter,strict,[])):
        if col.solve(assumptions=fixed+extra):
            m=set(col.get_model())
            b=tuple(P[next(i for i in range(10) if z(v,i) in m)] for v in range(12))
            ts=tuple((b[u]&b[v]).bit_count() for u,v in E)
            assert all(t in {2:(1,2),4:(0,1),6:(0,)}[x] for x,t in zip(xs,ts))
            return stage,b,ts
    return 3,None,None

def box_clause(ts,p):
    return [a(j) if t==0 else c(j) if t==1 else -a(j) for j,t in zip(p,ts)]
def pilot(seconds,limit):
    outer=Solver(name="g4",bootstrap_with=base+lexclauses(9))
    start=time.monotonic(); stats=Counter(); units=Counter()
    witness=None
    for _ in range(limit):
        if time.monotonic()-start>seconds: break
        if not outer.solve():
            print("EXHAUSTED"); break
        m=set(outer.get_model())
        xs=tuple(2 if a(i) in m else 6 if c(i) in m else 4 for i in range(30))
        stage,b,ts=coloring(xs)
        stats[stage]+=1; units[xs.count(6)]+=1
        if stage==3:
            witness=xs; print("INTEGRAL FAILURE",xs); break
        for cl in {tuple(sorted(box_clause(ts,p))) for p in perms}:
            outer.add_clause(cl)
    outer.delete()
    print("seconds",round(time.monotonic()-start,2),"coloring stages",sorted(stats.items()),
          "unit counts",sorted(units.items()),flush=True)
    return witness
'''
Path("ico7_search.py").write_text(src)
import ico7_search as s
print("edge order",s.E,"cycles",{k:len(v) for k,v in s.cyc.items()},
      "eligibility clauses",len(s.base),flush=True)
w=s.pilot(125,3000)
if w: Path("ico7_candidate.json").write_text(s.json.dumps(w))
```
