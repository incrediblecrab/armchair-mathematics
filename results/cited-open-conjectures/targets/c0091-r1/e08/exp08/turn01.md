```python
from pathlib import Path
src = r'''
import itertools as it
import networkx as nx
from collections import Counter, defaultdict
from pysat.solvers import Solver

P = tuple(it.permutations(range(3)))
C4 = tuple(it.permutations(range(4)))

def parents():
    H = nx.Graph()
    H.add_edge(0,1)
    for k,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
        H.add_edges_from([(a,k),(k,b),(k,k+5)])
    nx.add_cycle(H,range(9,14))
    M = nx.Graph()
    def site(o,cycles,paths):
        for c in cycles: nx.add_cycle(M,[o+x for x in c])
        for p in paths: nx.add_path(M,[o+x for x in p])
    site(0,[(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)])
    site(12,[(0,1,6),(0,1,8,2,9,4),(3,5,7,10)],[(2,3),(4,11,5),(6,7)])
    for o in (24,34,44):
        site(o,[(0,6,1,7),(3,8,5,9)],[(0,4,2,1),(2,3),(4,5)])
    ports=[(11,8,10,9),(22,20,21,23)]+[tuple(o+x for x in (9,8,7,6)) for o in (24,34,44)]
    for i,j in it.combinations(range(5),2):
        M.add_edge(ports[i][j-1], ports[j][i])
    assert all(nx.is_connected(g) and set(dict(g.degree()).values())=={3} for g in (H,M))
    s=list(map(int,'010212103333122122010000320320111113013122301212023310'))
    assert all(s[v]!=s[w] for v,w in M.edges) and all(len({s[w] for w in M[v]})==2 for v in M)
    return H,M

def rawtiles():
    H,M=parents()
    for keep in it.combinations(range(5),2):
        cut=[i for i in range(5) if i not in keep]
        L=[4+i for i in cut]; R=[9+i for i in cut]
        g=H.copy(); g.remove_edges_from(zip(L,R))
        for d in (0,1,2):
            for seq in it.product(tuple(it.product(range(3),repeat=2)),repeat=d):
                h=g.copy(); l=L.copy(); r=R.copy()
                for step,(i,j) in enumerate(seq):
                    a=14+2*step; b=a+1
                    h.add_edges_from([(l[i],a),(a,b),(b,r[j])]); l[i]=a; r[j]=b
                yield ('S'+str(d),keep,seq), h, tuple(l),tuple(r)
    for name,g in [('H',H),('M',M)]:
        for u,v in it.combinations(sorted(g),2):
            if nx.shortest_path_length(g,u,v)<3: continue
            h=g.copy(); h.remove_nodes_from((u,v))
            if nx.is_connected(h):
                yield (name,u,v),h,tuple(sorted(g[u])),tuple(sorted(g[v]))

def tiles():
    # Ignore wire order for isomorphism only: every actual ordering is available at gluing.
    groups=defaultdict(list); out=[]; mult=[]
    from networkx.algorithms.isomorphism import categorical_node_match
    match=categorical_node_match('side',0)
    for key,h,l,r in rawtiles():
        assert len(set(l+r))==6 and all(h.degree(v)==(2 if v in l+r else 3) for v in h)
        for v in h: h.nodes[v]['side']=1 if v in l else 2 if v in r else 0
        sig=(key[0],nx.weisfeiler_lehman_graph_hash(h,node_attr='side',iterations=6))
        for i in groups[sig]:
            if nx.is_isomorphic(out[i][1],h,node_match=match):
                mult[i]+=1; break
        else:
            i=len(out); groups[sig].append(i); out.append((key,h,l,r)); mult.append(1)
    return out,mult

class PoleSAT:
    def __init__(self,t):
        _,g,l,r=t
        verts=sorted(g); n=len(verts); ix={v:i for i,v in enumerate(verts)}
        self.l=[ix[v] for v in l]; self.r=[ix[v] for v in r]; self.n=n
        adj=[list(map(ix.get,g[v])) for v in verts]+[[] for _ in range(6)]
        for j,v in enumerate(self.l+self.r):
            adj[v].append(n+j); adj[n+j].append(v)
        def x(v,c): return 4*v+c+1
        self.x=x; cnf=[]
        for v,nb in enumerate(adj):
            row=[x(v,c) for c in range(4)]
            cnf.append(row); cnf.extend([[-a,-b] for a,b in it.combinations(row,2)])
            for w in nb:
                if w>v: cnf.extend([[-x(v,c),-x(w,c)] for c in range(4)])
            if v<n:
                a,b,d=nb
                for c in range(4): cnf.append([-x(a,c),-x(b,c),-x(d,c)])
                for i,j,k in it.permutations(range(4),3):
                    cnf.append([-x(a,i),-x(b,j),-x(d,k)])
        self.sol=Solver(name='g4',bootstrap_with=cnf)
        self.left=tuple(z for j,v in enumerate(self.l) for z in (n+j,v))
        self.right=tuple(z for j,v in enumerate(self.r) for z in (v,n+3+j))
    def solve(self,L=None,R=None):
        ass=[]
        for s,vs in [(L,self.left),(R,self.right)]:
            if s is not None: ass.extend(self.x(v,c) for v,c in zip(vs,s))
        return self.sol.solve(assumptions=ass)
    def close(self): self.sol.delete()
'''
Path('ring3lab.py').write_text(src)
exec(src)
import time,pickle
t0=time.monotonic()
ts,m=tiles()
with open('ring3tiles.pkl','wb') as f: pickle.dump((ts,m),f)
stats=defaultdict(Counter)
for t,k in zip(ts,m):
    st=stats[t[0][0]]; st['raw']+=k; st['reps']+=1
    s=PoleSAT(t); st['open']+=s.solve()
    z=(0,1)*3
    st['constant_diagonal']+=s.solve(z,z)
    a=s.solve(z,None); b=s.solve(None,z)
    st['constant_on_L']+=a; st['constant_on_R']+=b
    s.close()
print({k:dict(v) for k,v in stats.items()})
print('seconds',round(time.monotonic()-t0,2))
```
