```python
from pathlib import Path
import runpy, time
from collections import Counter

src = r'''
import itertools as I
from collections import Counter, defaultdict
from operator import itemgetter
import networkx as nx
from pysat.solvers import Glucose4

def edge(u,v):
    return (u,v) if u<=v else (v,u)

def multi(E):
    g=nx.MultiGraph()
    g.add_edges_from(E)
    return g

def kernels(limit):
    levels={2:[((0,0),(0,1),(1,1)),((0,1),)*3]}
    for m in range(4,limit+1,2):
        a,b=m-2,m-1
        buckets=defaultdict(list)
        out=[]
        def add(E):
            E=tuple(sorted(edge(x,y) for x,y in E))
            g=multi(E)
            profile={v:(g.number_of_edges(v,v),tuple(sorted(len(d) for d in g[v].values()))) for v in g}
            key=tuple(sorted(tuple(sorted((d,profile[v]) for v,d in D.items()))
                             for _,D in nx.all_pairs_shortest_path_length(g)))
            if any(nx.is_isomorphic(g,h) for h in buckets[key]): return
            buckets[key].append(g)
            out.append(E)
        for E in levels[m-2]:
            for i,(u,v) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((u,a),(a,b),(a,b),(b,v)))
                add(R+((u,a),(a,v),(a,b),(b,b)))
                for j in range(i+1,len(E)):
                    x,y=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((u,a),(v,a),(x,b),(y,b),(a,b)))
        levels[m]=sorted(out)
    return levels

def placements(E):
    starts={}
    lower=[]
    comparisons=[]
    for i,(u,v) in enumerate(E):
        starts.setdefault((u,v),i)
        other=i>starts[u,v]
        if other: comparisons.append((i-1,i))
        lower.append(2 if u==v else int(other))
    r=5-sum(lower)
    if r<0: return
    g=multi(E)
    perms=set()
    for f in nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter():
        p=tuple(starts[edge(f[u],f[v])]+i-starts[u,v] for i,(u,v) in enumerate(E))
        if p!=tuple(range(len(E))): perms.add(p)
    images=[itemgetter(*p) for p in sorted(perms)]
    for extra in I.combinations_with_replacement(range(len(E)),r):
        L=lower.copy()
        for i in extra: L[i]+=1
        if any(L[i]>L[j] for i,j in comparisons): continue
        L=tuple(L)
        if all(L<=f(L) for f in images): yield L

def cap(E,L):
    m=max(max(e) for e in E)+1
    h=nx.Graph()
    h.add_nodes_from(range(m))
    t=m
    for (u,v),d in zip(E,L):
        nx.add_path(h,[u,*range(t,t+d),v])
        t+=d
    ports=sorted(x for x in h if h.degree(x)==2)
    assert len(ports)==5 and len(h)==m+5 and nx.is_connected(h)
    # Construct an explicit simple cubic parent and delete its marked induced P3.
    a,b,c=t,t+1,t+2
    h.add_edges_from([(a,b),(b,c),(a,ports[0]),(a,ports[1]),(b,ports[2]),
                      (c,ports[3]),(c,ports[4])])
    assert all(d==3 for _,d in h.degree()) and not h.has_edge(a,c)
    h.remove_nodes_from((a,b,c))
    return h

ORDERS=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
PATS=sorted((p for p in I.product(range(4),repeat=5)
             if all(p[i]!=p[i-1] for i in range(5))
             and tuple(dict.fromkeys(p))==tuple(range(len(set(p))))),
            key=lambda p:(-len(set(p)),p))
assert len(ORDERS)==12 and Counter(len(set(p)) for p in PATS)=={3:5,4:5}
RB=tuple(range(5))

def cnf(adj,k):
    x=lambda v,c:k*v+c+1
    F=[]
    # One-hot colours; proper edges. A selector certifies an equal neighbour pair;
    # the monochrome clauses ensure that the third neighbour differs.
    nxt=len(adj)*k
    for v,row in enumerate(adj):
        F.append([x(v,c) for c in range(k)])
        F.extend([-x(v,c),-x(v,d)] for c,d in I.combinations(range(k),2))
        for w in row:
            if v<w: F.extend([-x(v,c),-x(w,c)] for c in range(k))
        if len(row)==1: continue
        assert len(row)==3
        F.extend([-x(w,c) for w in row] for c in range(k))
        F.append([nxt+1,nxt+2,nxt+3])
        for u,w in I.combinations(row,2):
            nxt+=1
            F.extend([-nxt,-x(u,c),x(w,c)] for c in range(k))
    return F

class Cap:
    def __init__(self,g):
        self.n=n=len(g)
        self.ports=ports=sorted(v for v in g if g.degree(v)==2)
        self.adj=[sorted(g[v]) for v in range(n)]+[[v] for v in ports]
        for j,v in enumerate(ports): self.adj[v].append(n+j)
        self.sol={k:Glucose4(bootstrap_with=cnf(self.adj,k)) for k in (4,5)}
    def closed(self,o):
        n=self.n
        adj=[r.copy() for r in self.adj]
        for i,j in enumerate(o): adj[n+j].extend((n+o[i-1],n+o[(i+1)%5]))
        return adj
    def solve(self,k,o,p):
        n=self.n
        ass=[]
        for i,j in enumerate(o):
            a,b=p[i-1],p[(i+1)%5]
            ass.append(1+k*(n+j)+p[i])
            forbidden=(a,) if a==b else (c for c in range(k) if c not in (a,b))
            ass.extend(-(1+k*self.ports[j]+c) for c in forbidden)
        s=self.sol[k]
        if not s.solve(assumptions=ass): return None
        M=s.get_model()
        cols=[next(c for c in range(k) if M[k*v+c]>0) for v in range(n+5)]
        assert all(cols[n+j]==p[i] for i,j in enumerate(o))
        for v,row in enumerate(self.closed(o)):
            seen={cols[w] for w in row}
            assert len(seen)==2 and cols[v] not in seen
        return cols
    def close(self):
        for s in self.sol.values(): s.delete()

def hit(x,o,w):
    import base64,zlib
    adj=x.closed(o)
    F=cnf(adj,4)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof()
    print("HIT adjacency",adj,"five",w,"unfixed four clauses",len(F),
          "proof lines",len(proof),flush=True)
    print("DRAT zlib/base64",base64.b64encode(zlib.compress(
          ("\n".join(proof)+"\n").encode())).decode(),flush=True)
    raise SystemExit

def screen(g,stats):
    x=Cap(g)
    try:
        for o in ORDERS:
            w=x.solve(5,o,RB)
            if w is None:
                stats[0]+=1
                continue
            for i,p in enumerate(PATS,1):
                if x.solve(4,o,p) is not None:
                    stats[i]+=1
                    break
            else:
                hit(x,o,w)
    finally:
        x.close()
'''
p=Path('pentcap_kernel_v1.py')
if not p.exists():
    with p.open('x') as out: out.write(src)
else:
    assert p.read_text()==src
print('previous module persisted:',Path('pentcap_4a1_search.py').is_file(),flush=True)
d=runpy.run_path(str(p.resolve()))
t=time.monotonic()
levels=d['kernels'](8)
print('connected cubic multigraph kernels:',{n:len(v) for n,v in levels.items()},flush=True)
for m,es in levels.items():
    stats=Counter()
    num=0
    for E in es:
        for L in d['placements'](E):
            g=d['cap'](E,L)
            d['screen'](g,stats)
            num+=1
    if m in (2,4): assert num=={2:6,4:52}[m]
    assert sum(stats.values())==12*num
    print('cap vertices',m+5,'cap types',num,'orders',12*num,
          'rainbow feasible',12*num-stats[0],
          'histogram (0=rainbow UNSAT; i=first extending four-pattern)',sorted(stats.items()),
          'elapsed',round(time.monotonic()-t,1),flush=True)
print('NO HIT',flush=True)
```
