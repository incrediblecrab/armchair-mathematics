```python
from pathlib import Path
w = Path("/tmp/packing-ring-3zde2x3d")
(w/"transfer.py").write_text(r'''
import itertools as it
import networkx as nx
from pysat.solvers import Glucose3
from collections import deque

rad = (1,1,2,3)
P = [p for p in it.product(*(range(s+1) for s in rad)) if p.count(0)==1]
N = len(P)
swap = [P.index((p[1],p[0],p[2],p[3])) for p in P]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
C = tuple(sum(1<<j for j,q in enumerate(P)
              if all(d+1+e>s for d,e,s in zip(p,q,rad)))
          for p in P)
def prod(a,b):
    memo = {0:0}
    def row(x):
        if x not in memo:
            t = x & -x
            memo[x] = b[t.bit_length()-1] | row(x-t)
        return memo[x]
    return tuple(row(x) for x in a)
def transpose(a):
    return tuple(sum(1<<i for i,r in enumerate(a) if r>>j&1) for j in range(N))
def le(a,b):
    return all(not (x & ~y) for x,y in zip(a,b))
def minima(ts):
    ans = []
    for t in sorted(set(ts),key=lambda t:sum(r.bit_count() for r in t)):
        if not any(le(s,t) for s in ans):
            ans.append(t)
    return ans
def diagonal(t):
    return [i for i,r in enumerate(t) if r>>i&1]

class Oracle:
    def __init__(self,G,u,v):
        self.S = S = Glucose3()
        dist = dict(nx.all_pairs_shortest_path_length(G))
        n = len(G)
        def x(i,c): return 4*i+c+1
        for i in G:
            S.add_clause([x(i,c) for c in range(4)])
            for a,b in it.combinations(range(4),2):
                S.add_clause([-x(i,a),-x(i,b)])
            for j,d in dist[i].items():
                if i<j:
                    for c,s in enumerate(rad):
                        if d<=s: S.add_clause([-x(i,c),-x(j,c)])
        self.ass = []
        last = 4*n
        for port in (u,v):
            ball = {}
            for c,s in enumerate(rad):
                ball[c,0] = x(port,c)
                for k in range(1,s):
                    last += 1
                    near = [x(i,c) for i,d in dist[port].items() if d<=k]
                    S.add_clause([-last]+near)
                    for z in near: S.add_clause([-z,last])
                    ball[c,k] = last
            ass = []
            for p in P:
                a = []
                for c,d in enumerate(p):
                    if d>0: a.append(-ball[c,d-1])
                    if d<rad[c]: a.append(ball[c,d])
                ass.append(a)
            self.ass.append(ass)
    def relation(self):
        rows = [0]*N
        for i in range(N):
            for j in range(N):
                if (i,j)>(swap[i],swap[j]): continue
                if self.S.solve(assumptions=self.ass[0][i]+self.ass[1][j]):
                    rows[i] |= 1<<j
                    rows[swap[i]] |= 1<<swap[j]
        return tuple(rows)
    def close(self):
        self.S.delete()

def oldbases(sharp):
    yield nx.petersen_graph()
    g = nx.cycle_graph(16)
    g.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
    yield g
    for rows in sharp:
        g = nx.Graph()
        for i,r in enumerate(rows):
            for j,a in enumerate(r):
                g.add_edge(5*i+j,5*i+(j+1)%5)
                g.add_edge(5*i+j,5*int(a)+rows[int(a)].index(str(i)))
        yield g
''')
import sys, json, pickle, time
sys.path.insert(0,str(w))
from transfer import *
start = time.monotonic()
rels = {}
for k,g in enumerate(oldbases(json.loads((w/"sharp.json").read_text()))):
    for u,v in list(g.edges()):
        g.remove_edge(u,v)
        oracle = Oracle(g,u,v)
        r = oracle.relation()
        oracle.close()
        rels.setdefault(r,(k,u,v))
        rels.setdefault(transpose(r),(k,v,u))
        g.add_edge(u,v)
    print("base, cumulative relations, seconds:",k,len(rels),round(time.monotonic()-start,1),flush=True)
ts = {}
for r,rep in rels.items():
    ts.setdefault(prod(r,C),rep)
(w/"old.pkl").write_bytes(pickle.dumps((rels,ts)))
t2 = {prod(a,b) for a in ts for b in ts}
t3 = {prod(a,b) for a in t2 for b in ts}
p = P.index((0,1,1,2))
print("states, relations, transfers, minimal, pair/triple products:",N,len(rels),len(ts),len(minima(ts)),len(t2),len(t3))
print("common p for pairs and triples:",all(t[p]>>p&1 for t in t2|t3))
print("minimal transfers (entry count, representative [old base index, ports]):",
      [(sum(x.bit_count() for x in t),ts[t]) for t in minima(ts)])
```
