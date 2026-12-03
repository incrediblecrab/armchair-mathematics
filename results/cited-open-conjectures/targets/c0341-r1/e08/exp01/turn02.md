```python
from pathlib import Path
import itertools as it
import time, json
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Execute source directly: the runner's script directory need not be its cwd.
path = Path("ico7_search.py")
if path.is_file():
    exec(compile(path.read_text(), str(path), "exec"))
else:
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
a=lambda i:i+1
c=lambda i:i+31
base=[[-a(i),-c(i)] for i in range(30)]
for t in sorted(cyc[3]):
    for i in t:
        j,k=(v for v in t if v!=i)
        base += [[-c(j),-c(k),a(i)],[-c(i),-a(j),-a(k)]]
for t in sorted(cyc[4]):
    for i in t: base.append([-a(i)]+[-c(j) for j in t if i!=j])
for t in sorted(cyc[5]): base.append([-c(j) for j in t])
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
P=[sum(1<<j for j in q) for q in it.combinations(range(5),2)]
def z(v,i): return 61+10*v+i
colcnf=[]
for v in range(12):
    colcnf.append([z(v,i) for i in range(10)])
    colcnf.extend([[-z(v,i),-z(v,j)] for i,j in it.combinations(range(10),2)])
colcnf.append([z(0,0)])
nr=lambda i:181+i
nd=lambda i:211+i
for i,(u,v) in enumerate(E):
    for j,k in it.product(range(10),repeat=2):
        t=(P[j]&P[k]).bit_count()
        binary=[-z(u,j),-z(v,k)]
        if t==0: colcnf.append([-nd(i)]+binary)
        if t==2: colcnf.append([-nr(i)]+binary)
        if t!=0: colcnf.append([-c(i)]+binary)
col=Solver(name="g4",bootstrap_with=colcnf)
def coloring(xs):
    fixed=[c(i) if x==6 else nd(i) if x==2 else nr(i) for i,x in enumerate(xs)]
    for stage,extra in enumerate(([nr(i) for i in range(30)]+
                                 [nd(i) for i,x in enumerate(xs) if x!=6],
                                 [nr(i) for i in range(30)],[])):
        if col.solve(assumptions=fixed+extra):
            m=set(col.get_model())
            b=tuple(P[next(i for i in range(10) if z(v,i) in m)] for v in range(12))
            ts=tuple((b[u]&b[v]).bit_count() for u,v in E)
            assert all(t in {2:(1,2),4:(0,1),6:(0,)}[x] for x,t in zip(xs,ts))
            return stage,b,ts
    return 3,None,None
def box_clause(ts,p):
    return [a(j) if t==0 else c(j) if t==1 else -a(j) for j,t in zip(p,ts)]
'''
    path.write_text(src)
    exec(compile(src,str(path),"exec"))

print("edge order", E, "cycle counts", {k:len(v) for k,v in cyc.items()},
      "eligibility clauses",len(base),flush=True)

# Independent truth-table check of the short-cycle clauses, including nonfacial cycles.
for n in (3,4,5):
    t=sorted(next(iter(cyc[n])))
    allowed={q for q in it.product((2,4,6),repeat=n)
             if not any(sum(lengths) in (3,5) for lengths in
                        it.product(*[(x,7-x) for x in q]))}
    sub=[cl for cl in base if all((abs(h)-1)%30 in t for h in cl)]
    for q in it.product((2,4,6),repeat=n):
        val={a(i):x==2 for i,x in zip(t,q)}|{c(i):x==6 for i,x in zip(t,q)}
        # Chordless or not, the edge set of a simple cycle contains no shorter cycle.
        assert (q in allowed)==all(any(val[abs(h)]==(h>0) for h in cl) for cl in sub)

outer=Solver(name="g4",bootstrap_with=base+lexclauses(9))
def block(ts):
    cls={tuple(sorted(box_clause(ts,p))) for p in perms}
    for cl in cls: outer.add_clause(cl)
    return len(cls)

log=Path("ico7_cert2.jsonl")
if log.exists():
    for line in log.read_text().splitlines():
        xs,b=json.loads(line)
        ts=[(b[u]&b[v]).bit_count() for u,v in E]
        assert all(t in {2:(1,2),4:(0,1),6:(0,)}[x] for x,t in zip(xs,ts))
        block(ts)

start=time.monotonic(); stats=Counter(); units=Counter(); images=0
with log.open("a") as out:
    while time.monotonic()-start<155 and sum(stats.values())<3500:
        if not outer.solve():
            print("EXHAUSTED",flush=True); break
        m=set(outer.get_model())
        xs=tuple(2 if a(i) in m else 6 if c(i) in m else 4 for i in range(30))
        stage,b,ts=coloring(xs)
        stats[stage]+=1; units[xs.count(6)]+=1
        if stage==3:
            print("INTEGRAL FAILURE",xs,flush=True)
            Path("ico7_candidate.json").write_text(json.dumps(xs))
            break
        assert all(v in P for v in b)
        print(json.dumps([xs,b],separators=(",",":")),file=out,flush=True)
        images+=block(ts)
        if sum(stats.values()) in (1,100,1000):
            print("sample",sum(stats.values()),"x",xs,"terminal color masks",b,flush=True)
print("elapsed",round(time.monotonic()-start,2),"stages",dict(stats),
      "unit counts",dict(sorted(units.items())),"symmetry box clauses",images,flush=True)
```
