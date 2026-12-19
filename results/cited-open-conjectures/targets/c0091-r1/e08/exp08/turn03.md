```python
from pathlib import Path
import sys, time, pickle, itertools as it
from collections import Counter, defaultdict
sys.path.insert(0, str(Path.cwd()))
start = time.monotonic()
print("saved inputs:", {p: Path(p).is_file() for p in
      ("ring3lab.py","ring3tiles.pkl","ring3dom.py","ring3core.pkl")}, flush=True)

if not Path("ring3lab.py").is_file():
    Path("ring3lab.py").write_text(r'''
import itertools as it
import networkx as nx
from collections import defaultdict
from pysat.solvers import Solver
P=tuple(it.permutations(range(3)))
C4=tuple(it.permutations(range(4)))
def parents():
    H=nx.Graph([(0,1)])
    for k,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
        H.add_edges_from([(a,k),(k,b),(k,k+5)])
    nx.add_cycle(H,range(9,14))
    M=nx.Graph()
    def site(o,cs,ps):
        for c in cs: nx.add_cycle(M,[o+x for x in c])
        for p in ps: nx.add_path(M,[o+x for x in p])
    site(0,[(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)])
    site(12,[(0,1,6),(0,1,8,2,9,4),(3,5,7,10)],[(2,3),(4,11,5),(6,7)])
    for o in (24,34,44): site(o,[(0,6,1,7),(3,8,5,9)],[(0,4,2,1),(2,3),(4,5)])
    ps=[(11,8,10,9),(22,20,21,23)]+[tuple(o+x for x in (9,8,7,6)) for o in (24,34,44)]
    for i,j in it.combinations(range(5),2): M.add_edge(ps[i][j-1],ps[j][i])
    return H,M
def rawtiles():
    H,M=parents()
    for keep in it.combinations(range(5),2):
        cut=[i for i in range(5) if i not in keep]
        L=[4+i for i in cut]; R=[9+i for i in cut]
        g=H.copy(); g.remove_edges_from(zip(L,R))
        for d in range(3):
            for seq in it.product(tuple(it.product(range(3),repeat=2)),repeat=d):
                h=g.copy(); l=L.copy(); r=R.copy()
                for s,(i,j) in enumerate(seq):
                    a=14+2*s; b=a+1
                    h.add_edges_from([(l[i],a),(a,b),(b,r[j])]); l[i]=a; r[j]=b
                yield ('S'+str(d),keep,seq),h,tuple(l),tuple(r)
    for name,g in [('H',H),('M',M)]:
        for u,v in it.combinations(sorted(g),2):
            if nx.shortest_path_length(g,u,v)<3: continue
            h=g.copy(); h.remove_nodes_from((u,v))
            if nx.is_connected(h): yield (name,u,v),h,tuple(sorted(g[u])),tuple(sorted(g[v]))
def tiles():
    groups=defaultdict(list); ts=[]; mult=[]
    match=nx.algorithms.isomorphism.categorical_node_match('side',0)
    for key,h,l,r in rawtiles():
        for v in h: h.nodes[v]['side']=1 if v in l else 2 if v in r else 0
        sig=(key[0],nx.weisfeiler_lehman_graph_hash(h,node_attr='side',iterations=6))
        for i in groups[sig]:
            if nx.is_isomorphic(ts[i][1],h,node_match=match):
                mult[i]+=1; break
        else:
            groups[sig].append(len(ts)); ts.append((key,h,l,r)); mult.append(1)
    return ts,mult
class PoleSAT:
    def __init__(self,t):
        _,g,l,r=t
        vs=sorted(g); n=len(vs); ix={v:i for i,v in enumerate(vs)}
        nb=[[ix[w] for w in g[v]] for v in vs]+[[] for j in range(6)]
        self.left=tuple(z for j,v in enumerate(l) for z in (n+j,ix[v]))
        self.right=tuple(z for j,v in enumerate(r) for z in (ix[v],n+3+j))
        for j,v in enumerate(l+r): nb[ix[v]].append(n+j); nb[n+j].append(ix[v])
        x=lambda v,c:4*v+c+1
        self.x=x; cnf=[]
        for v,adj in enumerate(nb):
            row=[x(v,c) for c in range(4)]
            cnf.append(row); cnf.extend([[-a,-b] for a,b in it.combinations(row,2)])
            for w in adj:
                if v<w: cnf.extend([[-x(v,c),-x(w,c)] for c in range(4)])
            if v<n:
                a,b,d=adj
                for c in range(4): cnf.append([-x(a,c),-x(b,c),-x(d,c)])
                for i,j,k in it.permutations(range(4),3): cnf.append([-x(a,i),-x(b,j),-x(d,k)])
        self.sol=Solver(name='g4',bootstrap_with=cnf)
    def solve(self,L=None,R=None):
        return self.sol.solve(assumptions=[self.x(v,c) for s,vs in ((L,self.left),(R,self.right))
                                           if s is not None for v,c in zip(vs,s)])
    def close(self): self.sol.delete()
''')
if not Path("ring3dom.py").is_file():
    Path("ring3dom.py").write_text(r'''
import itertools as it
from ring3lab import P,C4
def canon(a):
    d={}; return tuple(d.setdefault(x,len(d)) for x in a)
def swap(a): return tuple(a[i^1] for i in range(6))
def perm(a,p): return tuple(a[2*i+j] for i in p for j in (0,1))
def seamstates(test):
    edges=list(it.permutations(range(4),2))
    return sorted(a for w in it.product(edges,repeat=3) if test(a:=sum(w,())))
class Domain:
    def __init__(self,S):
        self.S=S; self.left=sorted({canon(s) for s in S})
        self.keys=sorted({canon(l+r) for l in self.left for r in S})
        self.index={a:i for i,a in enumerate(self.keys)}
    def table(self,sat): return sum(1<<i for i,a in enumerate(self.keys) if sat.solve(a[:6],a[6:]))
    def maps(self):
        maps=[]
        for rev in (0,1):
            for p,q in it.product(P,repeat=2):
                out=[]
                for a in self.keys:
                    l,r=a[:6],a[6:]
                    if rev: l,r=swap(r),swap(l)
                    out.append(self.index[canon(perm(l,p)+perm(r,q))])
                maps.append(out)
        return maps
def image(x,m):
    y=0
    while x:
        b=x&-x; x-=b; y|=1<<m[b.bit_length()-1]
    return y
def minima(seq):
    m=[]
    for a in sorted(set(seq), key=lambda x:(x.bit_count(),x)):
        if not any((a&b)==b for b in m): m.append(a)
    return m
''')
from ring3lab import tiles, PoleSAT
from ring3dom import Domain, seamstates, image, minima, canon
if Path("ring3tiles.pkl").is_file():
    with open("ring3tiles.pkl","rb") as f: ts,mult=pickle.load(f)
else:
    ts,mult=tiles()
    with open("ring3tiles.pkl","wb") as f: pickle.dump((ts,mult),f)
D=Domain(seamstates(lambda a:len(set(a))==2))
T=[]
for t in ts:
    s=PoleSAT(t); T.append(D.table(s)); s.close()
    if len(T)%250==0: print("tables",len(T),round(time.monotonic()-start,1),flush=True)
with open("ring3core.pkl","wb") as f: pickle.dump((D.S,T),f)
print("seam states, simultaneous colour orbits:",len(D.S),len(D.keys))
maps=D.maps()
orbits={x:{image(x,m) for m in maps} for x in set(T)}
U=set().union(*orbits.values())
mns=minima(U-{0})
print("oriented signatures, nonempty minima:",len(U),len(mns))
for name in ['S0','S1','S2','H','M']:
    X=[a for t,a in zip(ts,T) if t[0][0]==name]
    print(name,"empty",X.count(0),"distinct",len(set(X)),
          "smallest positive size",min((x.bit_count() for x in X if x),default=None))
tr=[D.index[canon(a[6:]+a[:6])] for a in D.keys]
rev=[image(a,tr) for a in mns]
bad=sum(not (ra&b) for ra in rev for b in mns)
print("nonclosing ordered nonempty-minimal pairs:",bad,"of",len(mns)**2)
print("time",round(time.monotonic()-start,1),flush=True)
```
