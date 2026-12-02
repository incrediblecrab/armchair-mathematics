```python
from pathlib import Path
import tempfile, sys, shutil, importlib.util, json, time
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="packing_bridge_"))
module = r'''
import networkx as nx
from itertools import combinations, product
from collections import defaultdict
from pysat.solvers import Minisat22

S = (1,1,2,3)
P = [p for p in product(*(range(s+1) for s in S)) if p.count(0)==1]
ALL = (1 << len(P))-1
def bits(m):
    return [j for j in range(len(P)) if m >> j & 1]
K = [sum(1<<j for j,q in enumerate(P) if all(a+1+b>s for a,b,s in zip(p,q,S))) for p in P]
def accepts(m):
    a=0
    for j in bits(m): a |= K[j]
    return a

def g6(g):
    h=nx.Graph()
    h.add_nodes_from(range(len(g)))
    h.add_edges_from(g.edges())
    return nx.to_graph6_bytes(h,header=False).strip().decode()
def ung(s): return nx.from_graph6_bytes(s.encode())
def edges(g): return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(a,b) in enumerate(es,len(g)):
        h.remove_edge(a,b)
        h.add_edges_from(((a,r),(r,b)))
    return h

def var(v,c): return 4*v+c+1
class Query:
    def __init__(self,g):
        self.ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
        self.top=4*len(g)
        cnf=[]
        for v,d in self.ds.items():
            vs=[var(v,c) for c in range(4)]
            cnf.append(vs)
            cnf.extend([-a,-b] for a,b in combinations(vs,2))
            for w,dist in d.items():
                if w>v:
                    cnf.extend([-var(v,c),-var(w,c)] for c,s in enumerate(S) if dist<=s)
        self.s=Minisat22(bootstrap_with=cnf)
        self.ports={}
    def new(self):
        self.top+=1
        return self.top
    def port(self,r):
        if r not in self.ports:
            tests=[]
            for c,s in enumerate(S):
                for t in range(1,s+1):
                    if t==1: z=-var(r,c)
                    else:
                        z=self.new()
                        xs=[var(v,c) for v,d in self.ds[r].items() if d<t]
                        for x in xs: self.s.add_clause([-z,-x])
                        self.s.add_clause([z]+xs)
                    tests.append((c,t,z))
            self.ports[r]=[[z if p[c]>=t else -z for c,t,z in tests] for p in P]
        return self.ports[r]
    def mask(self,r,ass=()):
        return sum(1<<j for j,ls in enumerate(self.port(r)) if self.s.solve(assumptions=[*ass,*ls]))
    def close(self): self.s.delete()

def key(g):
    rows=[]
    for v,ds in nx.all_pairs_shortest_path_length(g):
        layers=[0]*(max(ds.values())+1)
        same=[0]*len(layers)
        for w,i in ds.items():
            layers[i]+=1
            same[i]+=sum(ds[u]==i for u in g[w])
        rows.append((tuple(layers),tuple(same)))
    return tuple(sorted(rows))

def small(N):
    by={4:[nx.complete_graph(4)]}
    for n in range(6,N+1,2):
        bins=defaultdict(list)
        def add(h):
            b=bins[key(h)]
            if not any(nx.is_isomorphic(h,q) for q in b): b.append(h)
        for g in by[n-2]:
            for e,f in combinations(edges(g),2):
                h=sub(g,[e,f]); h.add_edge(n-2,n-1); add(h)
            for v in g:
                a,b,c=sorted(g[v]); x,y=n-2,n-1
                h=g.copy(); h.remove_edges_from([(v,b),(v,c)])
                h.add_edges_from([(v,x),(x,y),(y,v),(x,b),(y,c)]); add(h)
        for g in by.get(n-4,[]):
            for a,b in edges(g):
                w,x,y,z=range(n-4,n); h=g.copy(); h.remove_edge(a,b)
                h.add_edges_from([(a,w),(w,x),(w,y),(x,y),(x,z),(y,z),(z,b)]); add(h)
        for i in range(4,(n-2)//2+1,2):
            for g in by[i]:
                for f in by[n-2-i]:
                    for e in edges(g):
                        for t in edges(f):
                            h=nx.disjoint_union(sub(g,[e]),sub(f,[t]))
                            h.add_edge(i,n-1); add(h)
        by[n]=[g for b in bins.values() for g in b]
    return by
'''
(work/"bridge_lab.py").write_text(module)
sys.path.insert(0,str(work))
from bridge_lab import *

print("Workspace:",work,flush=True)
print("Local generators:",[(x,shutil.which(x)) for x in ("geng","nauty-geng","genreg","labelg","nauty-labelg") if shutil.which(x)],
      "modules:",[x for x in ("pynauty","igraph","rdkit") if importlib.util.find_spec(x)],flush=True)
t=time.monotonic()
by=small(12)
print("Cubic counts:",{n:len(v) for n,v in by.items()},flush=True)
assert [len(by[n]) for n in (4,6,8,10,12)]==[1,2,5,19,85]
cores=[]
for n,graphs in by.items():
    for g in graphs:
        q=Query(g)
        noD=q.s.solve(assumptions=[-var(v,3) for v in g])
        ok=q.s.solve()
        q.close()
        cores.append((g6(g),nx.diameter(g),not noD,ok))
cores.sort(key=lambda x:(x[3],not(x[1]==3 and x[2]),len(x[0]),x[0]))
assert sum(not ok for _,_,_,ok in cores)==1
(work/"cores.json").write_text(json.dumps(cores))
rows=[]
for s,diam,needD,ok in cores:
    g=ung(s)
    for e in edges(g):
        h=sub(g,[e]); q=Query(h); m=q.mask(len(g)); q.close()
        rows.append((s,e,m))
(work/"leaves.json").write_text(json.dumps(rows))
cnt=Counter(m for _,_,m in rows)
reps={m:(s,e) for s,e,m in reversed(rows)}
bad=[(m,n) for m in cnt for n in cnt if n>=m and not (accepts(m)&n)]
print("Profile index:",list(enumerate(P)))
print("Single-edge instances:",len(rows),"distinct masks:",len(cnt),"incompatible mask pairs:",bad)
print("mask, instances, attainable count, excluded opposite profiles, representative (graph6,edge):")
for m,k in sorted(cnt.items(),key=lambda z:(len(bits(accepts(z[0]))),len(bits(z[0])),z[0])):
    print(m,k,len(bits(m)),bits(ALL^accepts(m)),reps[m])
print("Petersen subdivisions:",Counter(m for s,e,m in rows if s==cores[0][0]))
print("Diameter-three D-requiring cores:",Counter(len(ung(s)) for s,d,h,o in cores if d==3 and h))
print("Elapsed seconds:",round(time.monotonic()-t,2))
```
